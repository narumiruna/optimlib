module

public import Optimlib.Analysis.ApproximationProfile
public import Mathlib.Algebra.BigOperators.Expect
import Optimlib.Analysis.IntervalScale
import Optimlib.Analysis.IntervalPacking
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open scoped BigOperators
open Module Finset Real PenalizedMinimizer ApproximationProfile

variable {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
  {W R δ c : ℝ} {H t j : ℕ} {E : Submodule ℝ (ι → ℝ)}

local notation "p" => (Fintype.card ι : ℝ)

private theorem interval_charge (hW : 1 < W) (he : 1 ≤ finrank ℝ E)
    (ht : 2 * p * W ^ (0.09 : ℝ) ≤ (t : ℝ)) {f : ℝ} (hf : f ≤ cost W E) :
    (2 * p ^ finrank ℝ E) * W ^ (f + 0.06) ≤ (t : ℝ) ^ finrank ℝ E * height E := by
  have hw := zero_lt_one.trans hW
  have hd := zero_lt_one.trans_le (one_le_height E)
  have he' : (1 : ℝ) ≤ finrank ℝ E := by exact_mod_cast he
  unfold cost at hf
  have hx : f + 0.06 ≤ 0.09 * (finrank ℝ E : ℝ) + logb W (height E) := by
    linarith only [hf, he']
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hW.le hx)
    (by positivity : 0 ≤ 2 * p ^ finrank ℝ E)).trans ?_
  rw [rpow_add hw, rpow_logb hw hW.ne' hd, rpow_mul_natCast hw.le, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hd.le
  have hh : (2 : ℝ) ≤ 2 ^ finrank ℝ E := le_self_pow₀ one_le_two (by omega)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) ht (finrank ℝ E))
  rw [mul_pow, mul_pow]
  gcongr

theorem short_interval_count (hW : 1 < W) (hR : 0 < R)
    (hsize : 2 * p ≤ W ^ (0.01 : ℝ)) (hH : W ^ (0.25 : ℝ) ≤ (H : ℝ))
    (hδ : 0 ≤ δ) (hr : (4 * (p * H)) ^ Fintype.card ι * δ ≤ (R ^ j)⁻¹)
    (hv : (R ^ j)⁻¹ < ‖v‖) (s : Finset (ι → ℤ))
    (hs : ∀ a ∈ s, ∀ i, 0 ≤ (a i : ℝ) ∧ (a i : ℝ) ≤ (H : ℝ) - 1)
    (h : ∀ z ∈ s, |integerPoint z ⬝ᵥ v.ofLp - c| ≤ δ) :
    (s.card : ℝ) ≤ W ^ (-F W R v j - 0.06) * (H : ℝ) ^ Fintype.card ι := by
  have hv' : v ≠ 0 := norm_pos_iff.mp ((by positivity : 0 < (R ^ j)⁻¹).trans hv)
  have hp : 1 ≤ Fintype.card ι := by
    by_contra! hp
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp (by omega)
    exact hv' (Subsingleton.elim _ _)
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hH' := (one_le_rpow hW.le (by norm_num : (0 : ℝ) ≤ 0.25)).trans hH
  obtain ⟨t, ht, hwt, hbox⟩ := interval_scale hp hW hsize hH
  obtain ⟨E, hE, hsep, hcov, hdist⟩ := exists_row_cover s v
    (one_le_mul_of_one_le_of_one_le hp' hH') (show 0 ≤ 2 * (p * t) by positivity) hδ
    (fun a ha i => by rw [abs_of_nonneg (hs a ha i).1]
                      exact (hs a ha i).2.trans (sub_le_self _ zero_le_one)) h
  have hf : E ∈ feasible R v j := ⟨hE, hdist.trans hr⟩
  have he : 1 ≤ finrank ℝ E := by
    by_contra! he
    obtain ⟨x, hx, hx'⟩ := HeightRange.approximates_iff_distance_le.mpr (hdist.trans hr)
    rw [Submodule.finrank_eq_zero.mp (by omega : finrank ℝ E = 0),
      Submodule.mem_bot] at hx
    rw [hx, WithLp.toLp_zero, sub_zero] at hx'
    exact hv.not_ge hx'
  have hz := interval_charge hW he hwt (F_le_cost hW hR hf)
  have hcount := (hsep.card_mul_le hE ht hcov hs).trans
    (mul_le_mul_of_nonneg_left hbox (by positivity))
  have hp₀ := zero_lt_one.trans_le hp'
  have hw := zero_lt_one.trans hW
  rw [← neg_add', rpow_neg hw.le, le_inv_mul_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * p ^ finrank ℝ E)
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hz (by positivity)).trans
    (hcount.trans_eq (by ring))

variable [DecidableEq ι]

/-- Tang and Lim, arXiv:2612.27844, Lemma 12. -/
theorem short_interval (q : ι → ℝ) (c : ℝ) (hW : 1 < W) (hR : 0 < R)
    (hsize : 2 * p ≤ W ^ (0.01 : ℝ)) (hH : W ^ (0.25 : ℝ) ≤ (H : ℝ))
    (hδ : 0 ≤ δ) (hr : (4 * (p * H)) ^ Fintype.card ι * δ ≤ (R ^ j)⁻¹)
    (hv : (R ^ j)⁻¹ < ‖v‖) :
    (𝔼 x : ι → Fin H, if |(∑ i, (q i + (x i).val) * v i) - c| ≤ δ then (1 : ℝ) else 0) ≤
      W ^ (-F W R v j - 0.06) := by
  let z (x : ι → Fin H) : ι → ℤ := fun i => (x i).val
  let s := {x ∈ (univ : Finset (ι → Fin H)) | |(∑ i, (q i + (x i).val) * v i) - c| ≤ δ}
  have hinj : Function.Injective z := by
    intro x y h
    exact funext fun i => Fin.ext (Int.ofNat_inj.mp (congrFun h i))
  have hp := (rpow_pos_of_pos (zero_lt_one.trans hW) _).trans_le hH
  rw [Fintype.expect_eq_sum_div_card, sum_boole, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_pow, div_le_iff₀ (by positivity)]
  change (s.card : ℝ) ≤ _
  rw [← card_image_of_injective _ hinj]
  apply short_interval_count (c := c - q ⬝ᵥ v.ofLp) hW hR hsize hH hδ hr hv
  · intro a ha i
    obtain ⟨x, _, rfl⟩ := mem_image.mp ha
    simp only [z, Int.cast_natCast]
    exact ⟨by positivity, le_sub_iff_add_le.mpr (by exact_mod_cast (x i).isLt)⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  have hvx := (mem_filter.mp hx).2
  change |(∑ i, (q i + (x i).val) * v i) - c| ≤ δ at hvx
  simp only [add_mul, sum_add_distrib] at hvx
  rw [sub_sub_eq_add_sub, add_comm]
  simpa only [z, integerPoint, dotProduct, Int.cast_natCast] using hvx

theorem short_interval_of_scale (q : ι → ℝ) (c : ℝ) (hW : 16 ≤ W)
    (hsize : 2 * p ≤ W ^ (0.01 : ℝ)) (hR : W ^ (3 * Fintype.card ι) ≤ R)
    (hH : W ^ (0.25 : ℝ) ≤ (H : ℝ)) (hH' : (H : ℝ) ≤ 2 * W)
    (hj : 0 < j) (hδ : 0 ≤ δ) (hr : δ ≤ (R ^ (j + 1))⁻¹) (hv : R⁻¹ < ‖v‖) :
    (𝔼 x : ι → Fin H, if |(∑ i, (q i + (x i).val) * v i) - c| ≤ δ then (1 : ℝ) else 0) ≤
      W ^ (-F W R v j - 0.06) := by
  have hW₁ : 1 < W := by linarith only [hW]
  have hW₀ := zero_lt_one.trans hW₁
  have hR₁ := (one_le_pow₀ hW₁.le).trans hR
  have hR₀ := zero_lt_one.trans_le hR₁
  have hv' := (one_div_le_one_div_of_le hR₀ (le_self_pow₀ hR₁ hj.ne'))
  rw [one_div, one_div] at hv'
  refine short_interval q c hW₁ hR₀ hsize hH hδ ?_ (hv'.trans_lt hv)
  have hh : 4 * (p * H) ≤ W ^ 2 := by
    have h₄ : 4 ≤ W ^ (0.5 : ℝ) := by
      rw [show (0.5 : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow]
      exact (le_sqrt (by norm_num) hW₀.le).mpr (by norm_num; exact hW)
    have hk : 4 * (2 * p) ≤ W :=
      (mul_le_mul h₄ hsize (by positivity) (by positivity)).trans
        (by rw [← rpow_add hW₀]; exact rpow_le_self_of_one_le hW₁.le (by norm_num))
    linarith only [mul_le_mul_of_nonneg_right hk hW₀.le,
      mul_le_mul_of_nonneg_left hH' (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hl : (4 * (p * H)) ^ Fintype.card ι ≤ R :=
    (pow_le_pow_left₀ (by positivity) hh _).trans (by
      rw [← pow_mul]
      exact (pow_le_pow_right₀ hW₁.le (Nat.mul_le_mul_right _ (by decide : 2 ≤ 3))).trans hR)
  refine (mul_le_mul hl hr hδ hR₀.le).trans_eq ?_
  rw [pow_succ, mul_inv, mul_left_comm, mul_inv_cancel₀ hR₀.ne', mul_one]

end Optimlib.RationalSubspace
