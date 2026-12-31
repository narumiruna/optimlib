module

public import Optimlib.Algorithm.WorkingSetRows
public import Optimlib.Analysis.DiagonalShift
public import Optimlib.Cone.PositiveSemidefinite.MarginShift

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Optimlib.SymmetricGrid

variable {n m W d : ℕ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "E" => EuclideanSpace ℝ (Fin m)

def perturb (base : Fin m → S) (u : SymmetricGrid n m W) (i : Fin m) : S :=
  base i + SymmetricMatrix.ofMatrix (Matrix.of fun j k => ((u i s(j, k)).val : ℝ)) (by
    ext j k
    simp [Sym2.eq_swap (a := k) (b := j)])

theorem perturb_apply (base : Fin m → S) (u : SymmetricGrid n m W) (i : Fin m) (j k : Fin n) :
    (perturb base u i).toMatrix j k = (base i).toMatrix j k + (u i s(j, k)).val := rfl

def perturbIdentity (base : Fin m → S) (u : SymmetricGrid 1 m W) (i : Fin m) : S :=
  base i + ((u i s(0, 0)).val : ℝ) • 1

def RespectsShifts (a : SymmetricGrid d m W → Fin m → S) : Prop :=
  ∀ ⦃u v i t⦄, DiagonalShift u v i t → ∀ j,
    a v j = a u j + (if j = i then (t : ℝ) else 0) • 1

theorem respectsShifts_perturb (base : Fin m → S) :
    RespectsShifts (perturb (W := W) base) := by
  intro u v i t h j
  ext a b
  have ht := congrArg (Int.cast (R := ℝ)) (h j a b)
  push_cast at ht
  simp only [SymmetricMatrix.toMatrix_add, SymmetricMatrix.toMatrix_smul,
    SymmetricMatrix.toMatrix_one, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, perturb_apply, ht]
  by_cases hi : j = i <;> by_cases hab : a = b <;> simp [hi, hab, add_assoc]

theorem respectsShifts_perturbIdentity (base : Fin m → S) :
    RespectsShifts (perturbIdentity (W := W) base) := by
  intro u v i t h j
  have ht := congrArg (Int.cast (R := ℝ)) (h j 0 0)
  push_cast at ht
  simp only [perturbIdentity, ht, and_true, add_smul, add_assoc]

private theorem adjoint_shift {a : SymmetricGrid d m W → Fin m → S} (ha : RespectsShifts a)
    {u v : SymmetricGrid d m W} {i : Fin m} {t : ℤ} (h : DiagonalShift u v i t) (x : E) :
    (rowMap (a v)).adjoint x = (rowMap (a u)).adjoint x + (x i * (t : ℝ)) • 1 := by
  rw [adjoint_rowMap_apply, adjoint_rowMap_apply]
  simp only [ha h, smul_add, smul_smul, sum_add_distrib, ite_smul, zero_smul, smul_ite,
    smul_zero, Fintype.sum_ite_eq']

private theorem primal_witness [NeZero n] (A : S →L[ℝ] E) (b : E) {ε : ℝ}
    (h : 3 * ε * (1 + ‖b.ofLp‖ + 2 * |(A.adjoint (-b)).minEigenvalue|) < ‖b‖ ^ 2) :
    ∃ z : E, ‖z.ofLp‖ ≤ 1 ∧ ⟪b, z⟫ < -(3 * ε) ∧ -(1 / 2) ≤ (A.adjoint z).minEigenvalue := by
  let L := 1 + ‖b.ofLp‖ + 2 * |(A.adjoint (-b)).minEigenvalue|
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L⁻¹ • -b, ?_, ?_, ?_⟩
  · rw [WithLp.ofLp_smul, WithLp.ofLp_neg, norm_smul, Real.norm_of_nonneg (by positivity),
      norm_neg, inv_mul_le_iff₀ hL]
    unfold L
    linarith [abs_nonneg (A.adjoint (-b)).minEigenvalue]
  · rw [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, mul_neg,
      neg_lt_neg_iff, lt_inv_mul_iff₀ hL, mul_comm L]
    exact h
  · rw [map_smul]
    refine le_trans ?_ (SymmetricMatrix.mul_le_minEigenvalue_smul _ (inv_nonneg.mpr hL.le))
    rw [le_inv_mul_iff₀ hL]
    unfold L
    linarith [norm_nonneg b.ofLp, neg_le_abs (A.adjoint (-b)).minEigenvalue]

variable [NeZero n] [NeZero d] [NeZero W] {a : SymmetricGrid d m W → Fin m → SymmetricMatrix (Fin n)}

theorem primal_margin_small [NeZero m] (ha : RespectsShifts a) (b : E)
    {ε : ℝ} (hε : ε < 1 / 6) (hb : ∀ v : SymmetricGrid d m W,
      3 * ε * (1 + ‖b.ofLp‖ + 2 * |((rowMap (a v)).adjoint (-b)).minEigenvalue|) <
        ‖b‖ ^ 2) :
    (𝔼 u : SymmetricGrid d m W, if |sdpPrimalMargin (rowMap (a u)) b| ≤ ε
      then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * d / W := by
  apply expect_le_of_diagonalShift
  intro u hu
  obtain ⟨i, σ, hσ, h⟩ := exists_shift_of_abs_sdpPrimalMargin_le hε hu
  exact ⟨i, σ, hσ, fun v t ht hs hv =>
    (h _ _ (adjoint_shift ha ht) hs (primal_witness _ _ (hb v))).not_ge ((le_abs_self _).trans hv)⟩

theorem dual_margin_small (ha : RespectsShifts a) (c : S)
    {ε : ℝ} (hε : ε < 1 / 2) (hc : ∀ u : SymmetricGrid d m W, ∃ Y : S, Y.toMatrix.PosSemidef ∧
      ⟪c, Y⟫ + ε * ⟪(1 : S), Y⟫ + 2 * ε * ∑ i, |rowMap (a u) Y i| < 0) :
    (𝔼 u : SymmetricGrid d m W, if |sdpDualMargin (rowMap (a u)) c| ≤ ε
      then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * d / W := by
  apply expect_le_of_diagonalShift
  intro u hu
  obtain ⟨i, σ, hσ, h⟩ := exists_shift_of_abs_sdpDualMargin_le hε hu (hc u)
  exact ⟨i, σ, hσ, fun v t ht hs hv =>
    (h _ _ (adjoint_shift ha ht) hs).not_ge ((le_abs_self _).trans hv)⟩

theorem primal_margin_zero [NeZero m] (ha : RespectsShifts a) {b : E} (hb : b ≠ 0) :
    (𝔼 u : SymmetricGrid d m W, if sdpPrimalMargin (rowMap (a u)) b = 0
      then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * d / W := by
  simpa only [abs_nonpos_iff] using primal_margin_small ha b
    (by norm_num : (0 : ℝ) < 1 / 6) (fun _ => by simpa using sq_pos_of_pos (norm_pos_iff.mpr hb))

theorem dual_margin_zero (ha : RespectsShifts a) {c : S} (hc : ¬ c.toMatrix.PosSemidef) :
    (𝔼 u : SymmetricGrid d m W, if sdpDualMargin (rowMap (a u)) c = 0
      then (1 : ℝ) else 0) ≤ 2 * (m : ℝ) * d / W := by
  have h : c ∉ positiveSemidefiniteCone (Fin n) := hc
  rw [mem_positiveSemidefiniteCone_iff_inner_nonneg] at h
  push Not at h
  obtain ⟨Y, hY, h⟩ := h
  simpa only [abs_nonpos_iff] using dual_margin_small ha c
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ => ⟨Y, hY, by simpa using h⟩)

end Optimlib.SymmetricGrid
