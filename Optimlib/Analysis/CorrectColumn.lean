module

public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedPivot

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {R z δ : ℝ} {M L P : Matrix (Fin n) (Fin n) ℝ}
  {σ : Equiv.Perm (Fin n)} {k : Fin n} {I : Finset (Fin n)}

theorem correct_column (hR : 4 ≤ R) (hn : (n : ℝ) ≤ R) (hz : 0 < z) (hd : z ≤ δ)
    (hL : ∀ i j, i < j → L (σ i) j = 0) (hp : ‖P‖ ≤ R ^ 4)
    (hi : ∀ i ∈ I, ∀ j, (Mᵀ * P) i j = (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hl : ∀ i, (∀ j ∉ Iic k, L i j = 0) → ∀ j, P i j = 0)
    (hb : ∀ i ∈ I, |(Mᵀ * L) i k| ≤ z / (δ * R ^ 8)) :
    ∃ v : Fin n → ℝ, (∀ j ≤ k, v (σ j) = L (σ j) k) ∧ (∀ i ∈ I, (Mᵀ *ᵥ v) i = 0) ∧
      ‖WithLp.toLp 2 (v - L.col k)‖ ≤ z / (δ * R ^ 3) := by
  have hR₀ : 0 < R := by linarith
  have hd₀ := hz.trans_le hd
  let x := fun i => if i ∈ I then (Mᵀ * L) i k else (0 : ℝ)
  refine ⟨L.col k - P *ᵥ x, ?_, ?_, ?_⟩
  · intro j hj
    have h := hl (σ j) fun b hbk => hL _ _ (lt_of_le_of_lt hj (lt_of_not_ge (mt mem_Iic.mpr hbk)))
    simp [Matrix.mulVec, dotProduct, h]
  · intro i h
    have he : ((Mᵀ * P) *ᵥ x) i = x i := by
      change (Mᵀ * P) i ⬝ᵥ x = _
      rw [funext (hi i h)]
      exact congrFun (Matrix.one_mulVec x) i
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.col_mul_eq_mulVec_col,
      Pi.sub_apply, he, Matrix.col_apply, show x i = _ from ite_eq_left h, sub_self]
  rw [sub_right_comm, sub_self, zero_sub, WithLp.toLp_neg, norm_neg]
  have hx : ‖WithLp.toLp 2 x‖ ≤ R * (z / (δ * R ^ 8)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [EuclideanSpace.norm_sq_eq, mul_pow]
    have hb' (i : Fin n) : ‖x i‖ ≤ z / (δ * R ^ 8) := by
      simp only [x, Real.norm_eq_abs]
      split
      · exact hb _ ‹_›
      · rw [abs_zero]; positivity
    refine (sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb' i) 2)).trans ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hn.trans (le_self_pow₀ (by linarith) (by decide))) (sq_nonneg _)
  refine (P.l2_opNorm_mulVec x).trans ((mul_le_mul hp hx (norm_nonneg _) (by positivity)).trans_eq ?_)
  field_simp

end Optimlib.PairedPivot
