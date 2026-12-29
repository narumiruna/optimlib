/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Complementarity.PMatrix
public import Optimlib.Complementarity.Problem

/-!
# Linear complementarity on the nonnegative orthant

The P-matrix condition is equivalent to having at most one solution for each right-hand
side. For two right-hand sides the same coordinate inequalities bound the distance
between any corresponding solutions. Neither assertion requires an existence theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace ℝ ι

/-- The linear complementarity problem for `M` and `q` is the orthant VI with
field `x ↦ M x + q`. -/
def IsLCPSolution (M : Matrix ι ι ℝ) (q x : V) : Prop :=
  IsVISolution (nonnegOrthant ι : Set V) (fun z => M.toEuclideanLin z + q) x

/-- Primal and slack coordinates are nonnegative and have zero product. -/
theorem isLCPSolution_iff (M : Matrix ι ι ℝ) (q x : V) :
    IsLCPSolution M q x ↔ ∀ i, 0 ≤ x i ∧ 0 ≤ (M.toEuclideanLin x + q) i ∧
      x i * (M.toEuclideanLin x + q) i = 0 :=
  isVISolution_nonnegOrthant_iff _ _

variable {M : Matrix ι ι ℝ} {q r x y : EuclideanSpace ℝ ι}

/-- Primal and slack differences have nonpositive product in every coordinate. -/
theorem IsLCPSolution.mul_sub_nonpos (hx : IsLCPSolution M q x) (hy : IsLCPSolution M r y)
    (i : ι) : (x - y) i * (M.toEuclideanLin (x - y) + (q - r)) i ≤ 0 := by
  obtain ⟨hx₀, ha, hxa⟩ := (isLCPSolution_iff M q x).mp hx i
  obtain ⟨hy₀, hb, hyb⟩ := (isLCPSolution_iff M r y).mp hy i
  rw [map_sub, sub_add_sub_comm, PiLp.sub_apply, PiLp.sub_apply]
  linarith only [hxa, hyb, mul_nonneg hx₀ hb, mul_nonneg hy₀ ha]

/-- Conditional sensitivity: for any two solutions the P-matrix constant controls
the change in the primal variable by the change in the right-hand side. -/
theorem IsLCPSolution.norm_sub_le (hx : IsLCPSolution M q x) (hy : IsLCPSolution M r y)
    (hM : IsPMatrix M) : ‖x - y‖ ≤ ‖q - r‖ / pMatrixAlpha M :=
  hM.norm_le_of_mul_nonpos (hx.mul_sub_nonpos hy)

/-- A positive coordinate product for a nonzero difference would violate complementarity. -/
theorem IsLCPSolution.unique (hx : IsLCPSolution M q x) (hy : IsLCPSolution M q y)
    (hM : IsPMatrix M) : x = y := by
  by_contra hxy
  obtain ⟨i, hi⟩ := (isPMatrix_iff M).mp hM (x - y) (sub_ne_zero.mpr hxy)
  exact hi.not_ge (by simpa using hx.mul_sub_nonpos hy i)

/-- A direction with no positive coordinate product gives two solutions for the same
right-hand side. Their slacks are the positive and negative parts of its image. -/
theorem lcp_solutions_of_mul_nonpos {z : V} (h : ∀ i, z i * M.toEuclideanLin z i ≤ 0) :
    let q := (M.toEuclideanLin z)⁺ - M.toEuclideanLin (z⁺)
    IsLCPSolution M q (z⁺) ∧ IsLCPSolution M q (z⁻) := by
  intro q
  have he : q = (M.toEuclideanLin z)⁻ - M.toEuclideanLin (z⁻) := by
    unfold q
    rw [sub_eq_sub_iff_sub_eq_sub, posPart_sub_negPart, ← map_sub, posPart_sub_negPart]
  constructor
  · rw [isLCPSolution_iff, show M.toEuclideanLin (z⁺) + q = (M.toEuclideanLin z)⁺ from
      add_sub_cancel _ _]
    intro i
    refine ⟨posPart_nonneg (z i), posPart_nonneg (M.toEuclideanLin z i), ?_⟩
    change (z i)⁺ * (M.toEuclideanLin z i)⁺ = 0
    rw [mul_eq_zero, posPart_eq_zero, posPart_eq_zero]
    exact (mul_nonpos_iff.mp (h i)).elim (fun h => .inr h.2) (fun h => .inl h.1)
  · rw [isLCPSolution_iff, he, add_sub_cancel]
    intro i
    refine ⟨negPart_nonneg (z i), negPart_nonneg (M.toEuclideanLin z i), ?_⟩
    change (z i)⁻ * (M.toEuclideanLin z i)⁻ = 0
    rw [mul_eq_zero, negPart_eq_zero, negPart_eq_zero]
    exact (mul_nonpos_iff.mp (h i)).elim (fun h => .inl h.1) (fun h => .inr h.2)

/-- Failure of the principal-minor test produces a right-hand side with distinct solutions. -/
theorem exists_two_lcp_solutions_of_not_isPMatrix (hM : ¬ IsPMatrix M) :
    ∃ q x y, IsLCPSolution M q x ∧ IsLCPSolution M q y ∧ x ≠ y := by
  rw [isPMatrix_iff] at hM
  push Not at hM
  obtain ⟨z, hz, h⟩ := hM
  obtain ⟨hx, hy⟩ := lcp_solutions_of_mul_nonpos h
  refine ⟨_, _, _, hx, hy, sub_ne_zero.mp ?_⟩
  rwa [posPart_sub_negPart]

/-- The P-matrix property is equivalent to uniqueness *when a solution exists*,
quantified over all right-hand sides. -/
theorem isPMatrix_iff_lcp_unique (M : Matrix ι ι ℝ) :
    IsPMatrix M ↔ ∀ q x y, IsLCPSolution M q x → IsLCPSolution M q y → x = y := by
  refine ⟨fun hM _ _ _ hx hy => hx.unique hy hM, ?_⟩
  intro h
  by_contra hM
  obtain ⟨q, x, y, hx, hy, hne⟩ := exists_two_lcp_solutions_of_not_isPMatrix hM
  exact hne (h q x y hx hy)

end Optimlib
