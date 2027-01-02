module

public import Optimlib.Analysis.TranslationCost
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

variable {ι : Type*} [Fintype ι]

private theorem exists_integerPoint_near (v : EuclideanSpace ℝ ι) :
    ∃ z : ι → ℤ, ‖v - WithLp.toLp 2 (integerPoint z)‖ ≤ (Fintype.card ι : ℝ) := by
  let z := fun i => ⌊v i⌋
  let u := v - WithLp.toLp 2 (integerPoint z)
  let b := EuclideanSpace.basisFun ι ℝ
  refine ⟨z, ?_⟩
  calc
    ‖u‖ = ‖∑ i, b.repr u i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ _ : ι, (1 : ℝ) := norm_sum_le_of_le _ fun i _ => by
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      change |Int.fract (v i)| ≤ 1
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact (Int.fract_lt_one _).le
    _ = _ := by simp

/-- Tang and Lim, arXiv:2612.27844, §4.1, (28), (30)–(31). -/
theorem approximate_center {E : Submodule ℝ (ι → ℝ)} {x : EuclideanSpace ℝ ι} {H : ℝ} {q : ℕ}
    (hd : 4 * (Fintype.card ι : ℝ) + 4 ≤ H) (hq : 1 ≤ q) (hx : residual E x = x) (hb : ‖x‖ ≤ 1) :
    ∃ z : ι → ℤ, ‖residual E (WithLp.toLp 2 (integerPoint z))‖ ≤ q * H ^ 15 ∧
      ‖x - ((q : ℝ) * H ^ 14)⁻¹ • residual E (WithLp.toLp 2 (integerPoint z))‖ ≤
        (Fintype.card ι : ℝ) * ((H ^ 14)⁻¹ / q) := by
  have hn := Nat.cast_nonneg (α := ℝ) (Fintype.card ι)
  have hH : 1 ≤ H := by linarith only [hd, hn]
  let a := (q : ℝ) * H ^ 14
  have ha : 1 ≤ a := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hq) (one_le_pow₀ hH)
  have ha₀ := zero_lt_one.trans_le ha
  obtain ⟨z, hz⟩ := exists_integerPoint_near (a • x)
  let y := WithLp.toLp 2 (integerPoint z)
  have he : ‖a • x - residual E y‖ ≤ (Fintype.card ι : ℝ) := by
    have h := (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ.norm_starProjection_apply_le
      (a • x - y)
    unfold residual at hx ⊢
    rw [map_sub, map_smul, hx] at h
    exact h.trans hz
  refine ⟨z, ?_, ?_⟩
  · have hax : ‖a • x‖ ≤ a := by
      rw [norm_smul_of_nonneg ha₀.le]
      exact mul_le_of_le_one_right ha₀.le hb
    have hdim : 1 + (Fintype.card ι : ℝ) ≤ H := by linarith only [hd, hn]
    refine (norm_le_norm_add_norm_sub (a • x) (residual E y)).trans ((add_le_add hax he).trans ?_)
    rw [pow_succ H 14, ← mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdim ha₀.le)
    rw [mul_add, mul_one]
    exact add_le_add le_rfl (le_mul_of_one_le_left hn ha)
  · have h := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr ha₀.le)
    rw [← norm_smul_of_nonneg (inv_nonneg.mpr ha₀.le), smul_sub, inv_smul_smul₀ ha₀.ne',
      mul_comm a⁻¹] at h
    rw [div_eq_mul_inv, ← mul_inv_rev]
    exact h

end Optimlib.TranslationCount
