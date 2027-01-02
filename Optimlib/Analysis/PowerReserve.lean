module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

open Real

namespace Optimlib.PowerGrid

def reserve (p : ℝ) : ℝ :=
  min (1 / 4) (min (1 - (2 : ℝ) ^ (1 - p)) ((2 : ℝ) ^ (1 - p⁻¹) - 1))

def reverse (p v : ℝ) : ℝ := 1 - v - reserve p * min v (1 - v)

variable {p β u v : ℝ}

theorem reserve_pos (hp : 1 < p) : 0 < reserve p := by
  rw [reserve, lt_min_iff, lt_min_iff]
  exact ⟨by norm_num, sub_pos.mpr (rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (sub_neg.mpr hp)), sub_pos.mpr (one_lt_rpow (by norm_num)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)))⟩

theorem reserve_le (p : ℝ) : reserve p ≤ 1 / 4 :=
  min_le_left _ _

theorem reserve_lower (hp : 1 < p) (hp' : p ≤ 2) : (p - 1) / 4 ≤ reserve p := by
  refine le_min (by linarith) (le_min ?_ ?_)
  · have h := (convexOn_rpow_left (by norm_num : (0 : ℝ) < 2)).2
      (Set.mem_univ (-1)) (Set.mem_univ 0) (sub_nonneg.mpr hp.le) (sub_nonneg.mpr hp')
      (by ring)
    simp only [smul_eq_mul, mul_neg_one, neg_sub, mul_zero, add_zero, rpow_neg_one,
      rpow_zero] at h
    linarith
  · have hα := sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hp).le
    have hlog := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [rpow_def_of_pos (by norm_num)]
    linarith only [mul_le_mul_of_nonneg_right hlog hα, mul_le_mul_of_nonneg_right hp' hα,
      mul_inv_cancel₀ (zero_lt_one.trans hp).ne', add_one_le_exp (log 2 * (1 - p⁻¹))]

theorem reverse_lower (hp : 1 < p) (v : ℝ) : 1 - (1 + reserve p) * v ≤ reverse p v := by
  unfold reverse
  linarith only [mul_le_mul_of_nonneg_left (min_le_left v (1 - v)) (reserve_pos hp).le]

theorem reverse_gap (hp : 1 < p) (huv : u ≤ v) :
    (1 - reserve p) * (v - u) ≤ reverse p u - reverse p v := by
  have h : min u (1 - u) ≤ min v (1 - v) + (v - u) := by
    rw [← min_add_add_right]
    exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  unfold reverse
  linarith only [mul_le_mul_of_nonneg_left h (reserve_pos hp).le]

theorem reverse_strictAntiOn (hp : 1 < p) : StrictAntiOn (reverse p) (Set.Icc 0 1) := by
  intro x _ y _ hxy
  exact sub_pos.mp ((mul_pos (by linarith [reserve_le p] : 0 < 1 - reserve p)
    (sub_pos.mpr hxy)).trans_le (reverse_gap hp hxy.le))

theorem reverse_nonneg (hp : 1 < p) (hv : 0 ≤ v) (hv' : v ≤ 1) : 0 ≤ reverse p v := by
  simpa [reverse] using (reverse_strictAntiOn hp).antitoneOn ⟨hv, hv'⟩
    (Set.right_mem_Icc.mpr zero_le_one) hv'

theorem reverse_le_one (hp : 1 < p) (hv : 0 ≤ v) (hv' : v ≤ 1) : reverse p v ≤ 1 := by
  simpa [reverse] using (reverse_strictAntiOn hp).antitoneOn (Set.left_mem_Icc.mpr zero_le_one)
    ⟨hv, hv'⟩ hv

private theorem two_mul_half_rpow (q : ℝ) : 2 * (1 / 2 : ℝ) ^ q = 2 ^ (1 - q) := by
  rw [one_div, ← rpow_neg_eq_inv_rpow, sub_eq_add_neg, rpow_add (by norm_num), rpow_one]

private theorem chord (hp : 1 < p) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) {x : ℝ} (hx : 0 ≤ x) :
    (1 - 2 * v + 2 * v * x) ^ p ≤ 1 - 2 * v + 2 * v * x ^ p := by
  have h := (convexOn_rpow hp.le).2 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr hx)
    (show 0 ≤ 1 - 2 * v by linarith) (show 0 ≤ 2 * v by positivity) (by ring)
  simpa only [smul_eq_mul, one_rpow, mul_one] using h

theorem chord_left (hp : 1 < p) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
    (1 - v) ^ p ≤ 1 - (1 + reserve p) * v := by
  have hk : reserve p ≤ 1 - (2 : ℝ) ^ (1 - p) := min_le_of_right_le (min_le_left _ _)
  rw [← two_mul_half_rpow] at hk
  have h := chord hp hv hv' (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [show 1 - 2 * v + 2 * v * (1 / 2) = 1 - v by ring] at h
  linarith only [h, mul_le_mul_of_nonneg_right hk hv]

theorem chord_right (hp : 1 < p) (hv : 0 ≤ v) (hv' : v ≤ 1 / 2) :
    1 - (1 - reserve p) * v ≤ (1 - v) ^ p⁻¹ := by
  have hp₀ := zero_lt_one.trans hp
  have hk : reserve p ≤ (2 : ℝ) ^ (1 - p⁻¹) - 1 := min_le_of_right_le (min_le_right _ _)
  rw [← two_mul_half_rpow] at hk
  have h := chord hp hv hv' (rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) p⁻¹)
  rw [rpow_inv_rpow (by norm_num) hp₀.ne',
    show 1 - 2 * v + 2 * v * (1 / 2) = 1 - v by ring] at h
  have h' := (le_rpow_inv_iff_of_pos (add_nonneg (by linarith : 0 ≤ 1 - 2 * v)
    (by positivity)) (by linarith) hp₀).mpr h
  linarith only [h', mul_le_mul_of_nonneg_right hk hv]

theorem pair (hp : 1 < p) (hb : 0.03 ≤ β) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hadj : (u = 0 ∧ β * v ≤ 0.001) ∨ (v = 1 ∧ β * (1 - u) ≤ 0.001) ∨
      (v ≤ 1 / 2 ∧ v = u ^ p⁻¹) ∨ (1 - u ≤ 1 / 2 ∧ 1 - u = (1 - v) ^ p⁻¹)) :
    β * (1 - u ^ p⁻¹) + 0.03 ≤ β * (reverse p v) ^ p⁻¹ + 0.04 := by
  have hβ : 0 ≤ β := by linarith
  have hp₀ := zero_lt_one.trans hp
  have hα := (inv_lt_one_of_one_lt₀ hp).le
  have hr := reverse_nonneg hp hv hv'
  obtain ⟨rfl, h⟩ | ⟨rfl, h⟩ | h := hadj
  · rw [zero_rpow (inv_pos.mpr hp₀).ne']
    have hlow : 1 - 5 / 4 * v ≤ (reverse p v) ^ p⁻¹ := by
      refine le_trans ?_ (self_le_rpow_of_le_one hr (reverse_le_one hp hv hv') hα)
      linarith only [reverse_lower hp v, mul_le_mul_of_nonneg_right (reserve_le p) hv]
    linarith only [h, mul_le_mul_of_nonneg_left hlow hβ]
  · linarith only [h, mul_le_mul_of_nonneg_left (self_le_rpow_of_le_one hu hu' hα) hβ,
      mul_nonneg hβ (rpow_nonneg hr p⁻¹)]
  suffices hi : 1 - u ^ p⁻¹ ≤ (reverse p v) ^ p⁻¹ by
    linarith only [mul_le_mul_of_nonneg_left hi hβ]
  rcases h with ⟨hhalf, heq⟩ | ⟨hhalf, heq⟩
  · rw [← heq, le_rpow_inv_iff_of_pos (sub_nonneg.mpr hv') hr hp₀]
    exact (chord_left hp hv hhalf).trans (reverse_lower hp v)
  · have hk : 0 ≤ 1 - reserve p := by linarith [reserve_le p]
    have hlow := reverse_gap hp hv'
    rw [show reverse p 1 = 0 by simp [reverse], sub_zero] at hlow
    have hpow := rpow_le_rpow (mul_nonneg hk (sub_nonneg.mpr hv')) hlow (inv_pos.mpr hp₀).le
    rw [mul_rpow hk (sub_nonneg.mpr hv'), ← heq] at hpow
    have hκ := self_le_rpow_of_le_one hk (sub_le_self _ (reserve_pos hp).le) hα
    have hc := chord_right hp (sub_nonneg.mpr hu') hhalf
    rw [sub_sub_cancel] at hc
    linarith only [hc, hpow, mul_le_mul_of_nonneg_right hκ (sub_nonneg.mpr hu')]

end Optimlib.PowerGrid
