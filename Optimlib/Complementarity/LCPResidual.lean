/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Complementarity.Linear
public import Optimlib.Variational.Hoffman
public import Optimlib.Variational.NaturalResidual

/-!
# Residual bounds for linear complementarity

The P-matrix estimate holds at every input. For general matrices we give a uniform
Hoffman bound on cells of the piecewise-linear residual that contain a solution.
A solution somewhere else does not suffice for that argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

noncomputable def lcpResidual (M : Matrix ι ι ℝ) (q : V) (t : ℝ) : V → V :=
  naturalResidual ⟨0, (nonnegOrthant ι).zero_mem⟩ (nonnegOrthant ι).isClosed
    (nonnegOrthant ι).convex (fun x => M.toEuclideanLin x + q) t

theorem lcpResidual_apply (M : Matrix ι ι ℝ) (q : V) (t : ℝ) (x : V) (i : ι) :
    lcpResidual M q t x i = min (x i) (t * (M.toEuclideanLin x + q) i) :=
  naturalResidual_nonnegOrthant _ _ _ _

variable {M : Matrix ι ι ℝ} {q x p : EuclideanSpace ℝ ι} {t : ℝ}

theorem lcpResidual_eq_zero_iff (ht : 0 < t) :
    lcpResidual M q t x = 0 ↔ IsLCPSolution M q x :=
  naturalResidual_eq_zero_iff _ _ _ ht _ _

/-- Subtracting the residual solves an LCP for a perturbed right-hand side. -/
theorem isLCPSolution_sub_residual (M : Matrix ι ι ℝ) (q x : V) (ht : 0 < t) :
    let r := lcpResidual M q t x
    IsLCPSolution M (q + (M.toEuclideanLin r - t⁻¹ • r)) (x - r) := by
  intro r
  rw [isLCPSolution_iff, map_sub,
    show M.toEuclideanLin x - M.toEuclideanLin r + (q + (M.toEuclideanLin r - t⁻¹ • r)) =
      M.toEuclideanLin x + q - t⁻¹ • r by abel]
  intro i
  have h : t * ((M.toEuclideanLin x + q - t⁻¹ • r) i) = t * (M.toEuclideanLin x + q) i - r i := by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, mul_inv_cancel_left₀ ht.ne']
  have ha : r i ≤ x i := (lcpResidual_apply M q t x i).le.trans (min_le_left _ _)
  have hb : r i ≤ t * (M.toEuclideanLin x + q) i :=
    (lcpResidual_apply M q t x i).le.trans (min_le_right _ _)
  refine ⟨sub_nonneg.mpr ha, (nonneg_of_mul_nonneg_right (h.ge.trans' ?_) ht), ?_⟩
  · exact sub_nonneg.mpr hb
  rw [mul_eq_zero, PiLp.sub_apply, sub_eq_zero]
  rcases le_total (x i) (t * (M.toEuclideanLin x + q) i) with hj | hj
  · exact Or.inl ((lcpResidual_apply M q t x i).trans (min_eq_left hj)).symm
  · right
    apply (mul_eq_zero.mp _).resolve_left ht.ne'
    rw [h, sub_eq_zero]
    exact ((lcpResidual_apply M q t x i).trans (min_eq_right hj)).symm

theorem IsLCPSolution.le_residual_bound (hp : IsLCPSolution M q p) (hM : IsPMatrix M)
    (ht : 0 < t) (x : V) :
    ‖x - p‖ ≤ (1 + (‖M.toEuclideanLin.toContinuousLinearMap‖ + 1 / t) / pMatrixAlpha M) *
      ‖lcpResidual M q t x‖ := by
  let r := lcpResidual M q t x
  have hs := (isLCPSolution_sub_residual M q x ht).norm_sub_le hp hM
  rw [add_sub_cancel_left] at hs
  calc
    _ ≤ ‖r‖ + ‖x - r - p‖ := by
      simpa only [show r + (x - r - p) = x - p by abel] using norm_add_le r (x - r - p)
    _ ≤ ‖r‖ + (‖M.toEuclideanLin.toContinuousLinearMap‖ + 1 / t) * ‖r‖ / pMatrixAlpha M := by
      apply add_le_add_right
      refine hs.trans (div_le_div_of_nonneg_right ((_root_.norm_sub_le _ _).trans ?_) hM.alpha_pos.le)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le, one_div, add_mul]
      exact add_le_add_left (M.toEuclideanLin.toContinuousLinearMap.le_opNorm r) _
    _ = _ := by unfold r; ring

namespace LCP

/-- Pick the primal row on `s` and the scaled slack row on its complement. -/
noncomputable def rows (M : Matrix ι ι ℝ) (t : ℝ) (s : Finset ι) : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := V) (F' := V)
    { toFun := fun x => WithLp.toLp 2 (fun i => if i ∈ s then x i else t * M.toEuclideanLin x i)
      map_add' := by
        intro u v
        ext i
        by_cases hi : i ∈ s <;> simp [hi, mul_add]
      map_smul' := by
        intro c u
        ext i
        by_cases hi : i ∈ s <;> simp [hi, mul_left_comm] }

noncomputable def rhs (q : V) (t : ℝ) (s : Finset ι) : V :=
  WithLp.toLp 2 fun i => if i ∈ s then 0 else -(t * q i)

/-- A cell is closed. Where both rows agree either choice is valid. -/
def cell (M : Matrix ι ι ℝ) (q : V) (t : ℝ) (s : Finset ι) : Set V :=
  {x | (rows M t s - rows M t sᶜ) x ≤ rhs q t s - rhs q t sᶜ}

variable {s : Finset ι}

theorem rows_sub_rhs (M : Matrix ι ι ℝ) (q : V) (t : ℝ) (s : Finset ι) (x : V) (i : ι) :
    (rows M t s x - rhs q t s) i = if i ∈ s then x i else t * (M.toEuclideanLin x + q) i := by
  by_cases hi : i ∈ s <;> simp [rows, rhs, hi, mul_add]

theorem mem_cell_iff : x ∈ cell M q t s ↔ ∀ i,
    if i ∈ s then x i ≤ t * (M.toEuclideanLin x + q) i else t * (M.toEuclideanLin x + q) i ≤ x i := by
  change rows M t s x - rows M t sᶜ x ≤ rhs q t s - rhs q t sᶜ ↔ _
  rw [← sub_nonpos, sub_sub_sub_comm, sub_nonpos]
  change (∀ i, (rows M t s x - rhs q t s) i ≤ (rows M t sᶜ x - rhs q t sᶜ) i) ↔ _
  apply forall_congr'
  intro i
  rw [rows_sub_rhs, rows_sub_rhs]
  by_cases hi : i ∈ s <;> simp [hi]

theorem exists_cell (M : Matrix ι ι ℝ) (q : V) (t : ℝ) (x : V) : ∃ s, x ∈ cell M q t s := by
  refine ⟨Finset.univ.filter fun i => x i ≤ t * (M.toEuclideanLin x + q) i, mem_cell_iff.mpr ?_⟩
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  split <;> order

theorem residual_on_cell (hx : x ∈ cell M q t s) : lcpResidual M q t x = rows M t s x - rhs q t s := by
  ext i
  rw [lcpResidual_apply, rows_sub_rhs]
  have h := mem_cell_iff.mp hx i
  by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte] at h ⊢
  · exact min_eq_left h
  · exact min_eq_right h

theorem cell_solutions (M : Matrix ι ι ℝ) (q : V) (s : Finset ι) (ht : 0 < t) :
    Mixed.polyhedron (rows M t s - rows M t sᶜ) (rhs q t s - rhs q t sᶜ)
      (rows M t s) (rhs q t s) = cell M q t s ∩ {p | IsLCPSolution M q p} := by
  ext z
  change z ∈ cell M q t s ∧ rows M t s z = rhs q t s ↔ z ∈ cell M q t s ∧ IsLCPSolution M q z
  refine and_congr_right fun hz => ?_
  rw [← lcpResidual_eq_zero_iff ht, residual_on_cell hz, sub_eq_zero]

theorem violation_on_cell (hx : x ∈ cell M q t s) :
    Mixed.violation (rows M t s - rows M t sᶜ) (rhs q t s - rhs q t sᶜ)
      (rows M t s) (rhs q t s) x = ‖lcpResidual M q t x‖ := by
  rw [Mixed.violation, residual_on_cell hx, posPart_eq_zero.mpr (sub_nonpos.mpr hx), norm_zero,
    zero_add]

/-- One constant for every right-hand side and every compatible cell. -/
theorem exists_residual_bound (M : Matrix ι ι ℝ) (ht : 0 < t) :
    ∃ H : ℝ, 0 < H ∧ ∀ (q : V) s (x : V), x ∈ cell M q t s →
      (cell M q t s ∩ {p | IsLCPSolution M q p}).Nonempty →
      Metric.infDist x {p | IsLCPSolution M q p} ≤ H * ‖lcpResidual M q t x‖ := by
  choose H hpos hbound using fun s : Finset ι =>
    Mixed.exists_hoffman (rows M t s - rows M t sᶜ) (rows M t s)
  obtain ⟨j, hj⟩ := Finite.exists_max H
  refine ⟨H j, hpos j, ?_⟩
  intro q s x hx hne
  rw [← cell_solutions M q s ht] at hne
  obtain ⟨p, hp, h⟩ := hbound s _ _ hne x
  rw [cell_solutions M q s ht] at hp
  rw [violation_on_cell hx] at h
  exact (Metric.infDist_le_dist_of_mem hp.2).trans (by
    rw [dist_eq_norm]
    exact h.trans (mul_le_mul_of_nonneg_right (hj s) (norm_nonneg _)))

end LCP
end Optimlib
