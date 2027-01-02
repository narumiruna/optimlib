module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Real Finset

/-- Tang and Lim (2026), arXiv:2612.27844, equation (26). -/
noncomputable def weight (W : ℝ) (q : ℕ) : ℝ := logb W q + 0.18

/-- Tang and Lim (2026), arXiv:2612.27844, equation (26). -/
noncomputable def multiplicity (W : ℝ) (q : ℕ) : ℕ :=
  ⌈(W ^ (1 / 100 : ℝ)) ^ (18 : ℕ) * (q : ℝ) ^ 2⌉₊

private theorem sqrt_div_sq_le {x : ℝ} (hx : 0 < x) :
    √(x + 1) / (x + 1) ^ 2 ≤ 2 * (1 / √x - 1 / √(x + 1)) := by
  have hy : 0 ≤ x + 1 := by positivity
  calc
    _ = 1 / (√(x + 1) * √(x + 1) ^ 2) := by
      rw [sq_sqrt hy, sq, ← div_div, sqrt_div_self', div_div]
    _ ≤ 1 / (√x * √(x + 1) ^ 2) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one
    _ ≤ _ := by
      field_simp
      nlinarith only [sq_sqrt hx.le, sq_sqrt hy, sq_nonneg (√(x + 1) - √x)]

private theorem sum_sqrt_div_sq_le (t : Finset ℕ) (ht : ∀ n ∈ t, 1 ≤ n) :
    (∑ n ∈ t, √(n : ℝ) / (n : ℝ) ^ 2) ≤ 3 := by
  let N := t.sup id
  have hsub : t ⊆ Ico 1 (N + 2) := fun n hn =>
    mem_Ico.mpr ⟨ht n hn, Nat.lt_add_right 1 (Nat.lt_succ_of_le (le_sup (f := id) hn))⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [sum_eq_sum_Ico_succ_bot (show 1 < N + 2 by omega), ← sum_Ico_add' _ 0 N 2,
    Nat.Ico_zero_eq_range, Nat.cast_one, sqrt_one, one_pow, div_one,
    show (3 : ℝ) = 1 + 2 by norm_num]
  refine add_le_add_right ?_ 1
  calc
    _ ≤ 2 * ∑ n ∈ range N, (1 / √(↑(n + 1) : ℝ) - 1 / √(↑(n + 2) : ℝ)) := by
      rw [mul_sum]
      refine sum_le_sum fun n _ => ?_
      rw [Nat.cast_add_one (n + 1)]
      exact sqrt_div_sq_le (by positivity)
    _ ≤ _ := by
      rw [sum_range_sub' (fun n => 1 / √(↑(n + 1) : ℝ)), zero_add, Nat.cast_one, sqrt_one, div_one]
      exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

private theorem class_of_le {W T K : ℝ} {q : ℕ} (hW : 1 < W) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (h : 4 * T * (√(q : ℝ) / (q : ℝ) ^ 2) ≤ W ^ (0.09 : ℝ) * K) :
    4 * W ^ (weight W q / 2) * T ≤ (multiplicity W q : ℝ) * K := by
  have hW₀ := zero_lt_one.trans hW
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw : W ^ (weight W q / 2) = W ^ (0.09 : ℝ) * √(q : ℝ) := by
    rw [weight, show (logb W q + 0.18) / 2 = 0.09 + logb W q * (1 / 2) by ring,
      rpow_add hW₀, rpow_mul hW₀.le, rpow_logb hW₀ hW.ne' hq₀, ← sqrt_eq_rpow]
  have hm : (W ^ (0.09 : ℝ)) ^ 2 * (q : ℝ) ^ 2 ≤ (multiplicity W q : ℝ) := by
    unfold multiplicity
    refine le_trans (le_of_eq ?_) (Nat.le_ceil _)
    rw [← rpow_mul_natCast hW₀.le, ← rpow_mul_natCast hW₀.le]
    norm_num
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [hw]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hm hK)
  linarith only [mul_le_mul_of_nonneg_left h (rpow_nonneg hW₀.le (0.09 : ℝ))]

/-- Tang and Lim (2026), arXiv:2612.27844, Lemma 7, equation (27). -/
theorem exists_class {Ω κ : Type*} [Fintype κ] [DecidableEq κ] {W : ℝ} (hW : 1 < W)
    (hk : 16 * (Fintype.card κ : ℝ) ≤ W ^ (0.09 : ℝ)) (s : Finset Ω) (hne : s.Nonempty)
    (q : Ω → ℕ) (label : Ω → κ) (hq : ∀ x ∈ s, 1 ≤ q x) :
    ∃ x ∈ s, 4 * W ^ (weight W (q x) / 2) * s.card ≤
      (multiplicity W (q x) : ℝ) * (s.filter fun y => q y = q x ∧ label y = label x).card := by
  let key (x : Ω) := (q x, label x)
  have hsub : s.image key ⊆ s.image q ×ˢ (univ : Finset κ) :=
    image_subset_iff.mpr fun x hx => mem_product.mpr ⟨mem_image_of_mem q hx, mem_univ _⟩
  have hcost : (∑ k ∈ s.image key, √(k.1 : ℝ) / (k.1 : ℝ) ^ 2) ≤ (Fintype.card κ : ℝ) * 3 := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
    simp only [sum_product, sum_const, nsmul_eq_mul, card_univ, ← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sqrt_div_sq_le _ (forall_mem_image.mpr hq)) (by positivity)
  have hsum : (∑ k ∈ s.image key, 4 * (s.card : ℝ) * (√(k.1 : ℝ) / (k.1 : ℝ) ^ 2)) ≤
      ∑ k ∈ s.image key, W ^ (0.09 : ℝ) * (s.filter fun y => key y = k).card := by
    rw [← mul_sum, ← mul_sum, ← Nat.cast_sum, ← card_eq_sum_card_image, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    linarith only [hk, hcost, Nat.cast_nonneg (α := ℝ) (Fintype.card κ)]
  obtain ⟨k, hk', hle⟩ := exists_le_of_sum_le (hne.image key) hsum
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hk'
  refine ⟨x, hx, class_of_le hW (hq x hx) (Nat.cast_nonneg _) ?_⟩
  simpa only [key, Prod.mk.injEq] using hle

end Optimlib.TranslationCount
