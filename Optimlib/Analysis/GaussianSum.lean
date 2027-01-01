module

public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ShiftedGaussian

open Real

private theorem round_sq_le (x : ℝ) : (round x : ℝ) ^ 2 ≤ (2 * x) ^ 2 := by
  have hr := round_le x 0
  rw [Int.cast_zero, sub_zero, abs_sub_comm] at hr
  rw [sq_le_sq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), two_mul]
  simpa only [sub_zero] using (abs_sub_le (round x : ℝ) x 0).trans
    (add_le_add hr (le_refl |x - (0 : ℝ)|))

private theorem antitone_gaussian {b : ℝ} (hb : 0 < b) :
    AntitoneOn (fun x : ℝ => exp (-b * x ^ 2)) (Set.Ici 0) := by
  intro x hx y _ hxy
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hx hxy 2) (neg_nonpos.mpr hb.le))

private theorem summable_gaussian {b : ℝ} (hb : 0 < b) :
    Summable (fun n : ℕ => exp (-b * (n : ℝ) ^ 2)) :=
  (antitone_gaussian hb).summable_of_integrableOn_Ioi_zero
    (integrable_exp_neg_mul_sq hb).integrableOn (fun _ _ => exp_nonneg _)

private theorem sum_le_centered {t : ℝ} (ht : 0 < t) (w : ℝ) (z : Finset ℤ) :
    ∑ k ∈ z, exp (-t * ((k : ℝ) + w) ^ 2) ≤
      1 + 2 * ∑' n : ℕ, exp (-(t / 4) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  let f (k : ℤ) := exp (-(t / 4) * (k : ℝ) ^ 2)
  have hs := summable_gaussian (show 0 < t / 4 by positivity)
  have h : HasSum f (1 + 2 * ∑' n : ℕ, exp (-(t / 4) * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    rw [two_mul, ← add_assoc]
    apply HasSum.of_nat_of_neg_add_one
    · simpa [f] using hs.hasSum_iff.mpr hs.tsum_eq_zero_add
    · simpa only [f, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, neg_sq,
        Nat.cast_add, Nat.cast_one] using ((summable_nat_add_iff 1).mpr hs).hasSum
  have hshift := (Equiv.addRight (round w)).hasSum_iff.mpr h
  calc
    _ ≤ ∑ k ∈ z, f (k + round w) := by
      refine Finset.sum_le_sum fun k _ => exp_le_exp.mpr ?_
      rw [← round_intCast_add]
      have hsq := round_sq_le ((k : ℝ) + w)
      linarith only [mul_le_mul_of_nonneg_left hsq ht.le]
    _ ≤ _ := (hshift.summable.sum_le_tsum z (fun _ _ => exp_nonneg _)).trans_eq hshift.tsum_eq

private theorem sum_le_integral {t : ℝ} (ht : 0 < t) (w : ℝ) (z : Finset ℤ) :
    ∑ k ∈ z, exp (-t * ((k : ℝ) + w) ^ 2) ≤ 1 + 4 / √t := by
  have hb : 0 < t / 4 := by positivity
  have h := (antitone_gaussian hb).tsum_add_one_le_integral
    (integrable_exp_neg_mul_sq hb).integrableOn (fun _ _ => exp_nonneg _)
  rw [integral_gaussian_Ioi] at h
  refine (sum_le_centered ht w z).trans (add_le_add le_rfl ?_)
  calc
    _ ≤ 2 * (√(π / (t / 4)) / 2) := by gcongr
    _ = √(π * 4) / √t := by rw [div_div_eq_mul_div, sqrt_div (by positivity)]; ring
    _ ≤ 4 / √t := by
      gcongr
      exact sqrt_le_iff.mpr ⟨by norm_num, by linarith [pi_le_four]⟩

private theorem scaled_sum_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (w : ℝ) (z : Finset ℤ) :
    √a * (∑ k ∈ z, exp (-t * (a * ((k : ℝ) + w) ^ 2))) ≤ √a + 4 / √t := by
  simp_rw [← mul_assoc, neg_mul t a]
  calc
    _ ≤ √a * (1 + 4 / √(t * a)) :=
      mul_le_mul_of_nonneg_left (sum_le_integral (mul_pos ht ha) w z) (sqrt_nonneg _)
    _ = _ := by
      rw [mul_add, mul_one, sqrt_mul ht.le, ← mul_div_assoc, mul_comm (√a),
        mul_div_mul_right _ _ (sqrt_pos_of_pos ha).ne']

theorem sum_le {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ht : 0 < t) (w : ℝ) (z : Finset ℤ) :
    √a * (∑ k ∈ z, exp (-t * (a * ((k : ℝ) + w) ^ 2))) ≤ 1 + 8 / √t := by
  refine (scaled_sum_le ha ht w z).trans (add_le_add (sqrt_le_one.mpr ha') ?_)
  gcongr
  norm_num

private theorem tail_le_geometric {a t : ℝ} (ha : 1 / 4 ≤ a) (ht : 64 ≤ t) :
    ∑' n : ℕ, exp (-(t * a / 4) * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * exp (-t / 16) := by
  have ht' : 0 < t := by linarith
  have ha' : 0 < a := by linarith
  let r := exp (-t / 16)
  have hr : 0 < r := exp_pos _
  have hr' : r ≤ 1 / 2 := by
    unfold r
    rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [add_one_le_exp (t / 16)]
  have hg := (hasSum_geometric_of_lt_one hr.le (show r < 1 by linarith)).mul_right r
  have hs := (summable_nat_add_iff 1).mpr (summable_gaussian (show 0 < t * a / 4 by positivity))
  calc
    _ ≤ ∑' n : ℕ, r ^ n * r := by
      refine hs.tsum_le_tsum (fun n => ?_) hg.summable
      rw [← pow_succ, ← exp_natCast_mul, exp_le_exp]
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by simp
      have hsq := le_self_pow₀ hn (by norm_num : 2 ≠ 0)
      have hta : t / 16 ≤ t * a / 4 := by nlinarith
      linarith only [mul_le_mul hta hsq (by positivity) (by positivity)]
    _ = (1 - r)⁻¹ * r := hg.tsum_eq
    _ ≤ 2 * r := by
      apply mul_le_mul_of_nonneg_right _ hr.le
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - r)]
      linarith

theorem sum_le_exp {a t : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (ht : 64 ≤ t) (w : ℝ) (z : Finset ℤ) :
    √a * (∑ k ∈ z, exp (-t * (a * ((k : ℝ) + w) ^ 2))) ≤ 1 + 8 * exp (-t / 16) := by
  have ht' : 0 < t := by linarith
  rcases le_total a (1 / 4) with h | h
  · refine (scaled_sum_le ha ht' w z).trans ?_
    have ha₀ : √a ≤ 1 / 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have ht₀ : 8 ≤ √t := (le_sqrt (by norm_num) ht'.le).mpr (by linarith)
    have ht₁ : 4 / √t ≤ 1 / 2 := (div_le_iff₀ (sqrt_pos_of_pos ht')).mpr (by linarith)
    linarith [exp_pos (-t / 16)]
  · simp_rw [← mul_assoc, neg_mul t a]
    refine (mul_le_of_le_one_left (by positivity) (sqrt_le_one.mpr ha')).trans ?_
    refine (sum_le_centered (mul_pos ht' ha) w z).trans ?_
    linarith [tail_le_geometric h ht, exp_pos (-t / 16)]

end Optimlib.ShiftedGaussian
