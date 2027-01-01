module

public import Optimlib.Analysis.RationalSubspace
public import Optimlib.Analysis.GaussianMoment
import Optimlib.Analysis.GaussianSum
import Optimlib.Analysis.QuadraticSum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Real

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

private theorem inverse_diag_le (hS : (S - 1).PosSemidef) (i : ι) : S⁻¹ i i ≤ 1 := by
  have hp : S.PosDef := by simpa using PosDef.one.add_posSemidef hS
  have h : (1 - S⁻¹).PosSemidef := by
    have hsq := posSemidef_conjTranspose_mul_self (1 - S⁻¹)
    have hmul := hS.conjTranspose_mul_mul_same S⁻¹
    rw [conjTranspose_sub, conjTranspose_one, hp.inv.isHermitian.eq] at hsq
    rw [hp.inv.isHermitian.eq, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at hmul
    simpa only [← Matrix.add_mul, sub_add_cancel, Matrix.one_mul] using hsq.add hmul
  simpa using sub_nonneg.mp (show 0 ≤ (1 : Matrix ι ι ℝ) i i - S⁻¹ i i from h.diag_nonneg)

private theorem shifted_sum_le {t b : ℝ} {l : ℕ} (hl : Fintype.card ι ≤ l)
    (hb : 1 ≤ b) (hS : (S - 1).PosSemidef)
    (h : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ (w : ℝ) (z : Finset ℤ),
      √a * (∑ k ∈ z, exp (-t * (a * ((k : ℝ) + w) ^ 2))) ≤ b)
    (v : ι → ℝ) (Z : Finset (ι → ℤ)) :
    (∑ z ∈ Z, exp (-t * ((v + integerPoint z) ⬝ᵥ (S⁻¹ *ᵥ (v + integerPoint z))))) ≤
      √S.det * b ^ l := by
  have hp : S.PosDef := by simpa using PosDef.one.add_posSemidef hS
  have hsum := ShiftedGaussian.sum_quadratic_le (zero_le_one.trans hb) h hp.inv
    (inverse_diag_le hS) v Z
  rw [det_nonsing_inv, Ring.inverse_eq_inv, sqrt_inv,
    inv_mul_le_iff₀ (sqrt_pos_of_pos hp.det_pos)] at hsum
  have hle := hsum.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hb hl) (sqrt_nonneg _))
  simpa only [add_comm v, integerPoint, Pi.add_def] using hle

theorem exists_shifted_row_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
      (l : ℕ), Fintype.card ι ≤ l → ∀ S : Matrix ι ι ℝ, (S - 1).PosSemidef →
        ∀ (v : ι → ℝ) (Z : Finset (ι → ℤ)),
        (∑ z ∈ Z, (1 + (v + integerPoint z) ⬝ᵥ (S⁻¹ *ᵥ (v + integerPoint z))) ^
          (-((l : ℝ) / 2 + 1 / 4))) ≤
          √S.det * (1 + C * exp (-c * (l : ℝ))) := by
  obtain ⟨C, c, hC, hc, h⟩ := ShiftedGaussian.exists_inverse_power_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro ι _ _ l hl S hS v Z
  have hp : S.PosDef := by simpa using PosDef.one.add_posSemidef hS
  refine h l _ (sqrt_nonneg _) Z _ ?_ ?_ ?_
  · intro z _
    simpa only [star_trivial] using hp.inv.posSemidef.dotProduct_mulVec_nonneg (v + integerPoint z)
  · intro t ht
    exact shifted_sum_le hl (le_add_of_nonneg_right (by positivity)) hS
      (fun _ ha ha' => ShiftedGaussian.sum_le ha ha' ht) v Z
  · intro t ht
    exact shifted_sum_le hl (le_add_of_nonneg_right (by positivity)) hS
      (fun _ ha ha' => ShiftedGaussian.sum_le_exp ha ha' ht) v Z

theorem exists_shifted_row_tsum_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (ι : Type*) [Fintype ι] [DecidableEq ι]
      (l : ℕ), Fintype.card ι ≤ l → ∀ S : Matrix ι ι ℝ, (S - 1).PosSemidef →
        ∀ v : ι → ℝ, let w := fun z : ι → ℤ =>
          (1 + (v + integerPoint z) ⬝ᵥ (S⁻¹ *ᵥ (v + integerPoint z))) ^
            (-((l : ℝ) / 2 + 1 / 4))
        Summable w ∧ (∑' z, w z) ≤ √S.det * (1 + C * exp (-c * (l : ℝ))) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_shifted_row_bound
  refine ⟨C, c, hC, hc, ?_⟩
  intro ι _ _ l hl S hS v w
  have hp : S.PosDef := by simpa using PosDef.one.add_posSemidef hS
  have hw : 0 ≤ w := by
    intro z
    exact rpow_nonneg (add_nonneg zero_le_one (by
      simpa only [star_trivial] using hp.inv.posSemidef.dotProduct_mulVec_nonneg
        (v + integerPoint z))) _
  have hsum : ∀ Z : Finset (ι → ℤ), (∑ z ∈ Z, w z) ≤ _ := h ι l hl S hS v
  exact ⟨summable_of_sum_le hw hsum, Real.tsum_le_of_sum_le hw hsum⟩

end Optimlib.RationalSubspace
