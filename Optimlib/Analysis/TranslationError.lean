module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationError

variable {B W H q a b e P R δ : ℝ} {m l l' : ℕ}

theorem div_le (hB : 16 ≤ B) (ha : (B ^ 60)⁻¹ < a) (hb : (B ^ 60)⁻¹ < b)
    (he : e ≤ 16 * B ^ 4 * (B ^ 160)⁻¹) : e / (a * b) ≤ (B ^ 35)⁻¹ := by
  have hB₀ : 0 < B := by linarith only [hB]
  have hτ : 0 < (B ^ 60)⁻¹ := by positivity
  calc
    _ ≤ 16 * B ^ 4 * (B ^ 160)⁻¹ / ((B ^ 60)⁻¹ * (B ^ 60)⁻¹) :=
      div_le_div₀ (by positivity) he (by positivity)
        (mul_le_mul ha.le hb.le hτ.le (hτ.trans ha).le)
    _ = 16 * (B ^ 36)⁻¹ := by field_simp
    _ ≤ (B ^ 35)⁻¹ := by field_simp; exact hB

theorem sq_le (hW : 1 < W) (hH : H = W ^ (1 / 100 : ℝ)) (hq : 0 < q)
    (hqH : q ≤ H ^ (26 * m)) (hm : W ^ m ≤ B) : q ^ 2 ≤ B := by
  calc
    q ^ 2 ≤ (H ^ (26 * m)) ^ 2 := pow_le_pow_left₀ hq.le hqH 2
    _ = W ^ (0.52 * (m : ℝ)) := by
      rw [← pow_mul, hH, ← Real.rpow_mul_natCast (zero_lt_one.trans hW).le]
      push_cast
      congr 1
      ring
    _ ≤ W ^ m := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hW.le
        (mul_le_of_le_one_left (Nat.cast_nonneg _) (by norm_num))
    _ ≤ B := hm

theorem mul_sq_le (hB : 16 ≤ B) (hq : q ^ 2 ≤ B) (he : e ≤ (B ^ 35)⁻¹) :
    e * q ^ 2 ≤ (B ^ 34)⁻¹ := by
  have hB₀ : 0 < B := by linarith only [hB]
  calc
    _ ≤ (B ^ 35)⁻¹ * B := mul_le_mul he hq (sq_nonneg _) (by positivity)
    _ = _ := by field_simp

theorem negligible (hB : 16 ≤ B) (hH : 1 ≤ H) (he : e * q ^ 2 ≤ (B ^ 34)⁻¹) :
    e * q ^ 2 < H ^ 61 / 4 ∧ e * q ^ 2 < H ^ 72 / 4 := by
  have h : e * q ^ 2 < 1 / 4 := by
    refine he.trans_lt ?_
    rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
    exact (show 4 < B by linarith only [hB]).trans_le
      (le_self_pow₀ (by linarith only [hB]) (by decide))
  exact ⟨h.trans_le (div_le_div_of_nonneg_right (one_le_pow₀ hH) (by norm_num)),
    h.trans_le (div_le_div_of_nonneg_right (one_le_pow₀ hH) (by norm_num))⟩

private theorem polynomial_le {u v n : ℕ} (hH : 8 ≤ H) (hP : P ≤ H)
    (hu : u ≤ n) (hv : v ≤ n) : P * (H ^ u + H ^ v) ≤ H ^ (n + 2) / 2 := by
  have hH₁ : 1 ≤ H := by linarith only [hH]
  calc
    _ ≤ H * (H ^ n + H ^ n) :=
      mul_le_mul hP (add_le_add (pow_le_pow_right₀ hH₁ hu) (pow_le_pow_right₀ hH₁ hv))
        (by positivity) (by positivity)
    _ ≤ H ^ (n + 2) / 2 := by
      rw [pow_add, ← two_mul]
      field_simp
      linarith only [hH]

/-- Tang and Lim (2026), arXiv:2612.27844, Lemma 8, equation (39). -/
theorem separation_lt (hH : 8 ≤ H) (hq : 0 < q) (hP : P ≤ H)
    (he : e * q ^ 2 < H ^ 61 / 4) (hδ : (H ^ 29)⁻¹ / q ^ 2 ≤ δ) :
    2 * e + P * (H ^ 75 + H ^ 88) * δ < H ^ 90 * δ := by
  have hH₀ : 0 < H := by linarith only [hH]
  have hδ₀ : 0 ≤ δ := le_trans (by positivity) hδ
  have hmain : H ^ 61 / q ^ 2 ≤ H ^ 90 * δ := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hδ (by positivity))
    field_simp
  have he' : 4 * e < H ^ 61 / q ^ 2 := by
    rw [lt_div_iff₀ (by positivity), mul_assoc]
    linarith only [he]
  have hp : P * (H ^ 75 + H ^ 88) ≤ H ^ 90 / 2 :=
    polynomial_le (n := 88) hH hP (by decide) le_rfl
  linarith only [he'.trans_le hmain, mul_le_mul_of_nonneg_right hp hδ₀]

/-- Tang and Lim (2026), arXiv:2612.27844, equation (28). -/
theorem radius_mul_width (H q : ℝ) :
    (H ^ 25)⁻¹ / q * ((H ^ 14)⁻¹ / q) = (H ^ 39)⁻¹ / q ^ 2 := by
  rw [div_mul_div_comm, ← mul_inv, ← pow_add, ← sq]

/-- Tang and Lim (2026), arXiv:2612.27844, Lemma 8, display after (39). -/
theorem abs_sub_lt {t t' : ℝ} (hH : 8 ≤ H) (hq : 0 < q) (hP : P ≤ H)
    (he : e * q ^ 2 < H ^ 72 / 4)
    (ht : |t - t'| ≤ e + P * (H ^ 62 / q ^ 2 + H ^ 98 * ((H ^ 39)⁻¹ / q ^ 2))) :
    |t - t'| < H ^ 72 / q ^ 2 := by
  have hH₀ : 0 < H := by linarith only [hH]
  have hr : H ^ 98 * ((H ^ 39)⁻¹ / q ^ 2) = H ^ 59 / q ^ 2 := by field_simp
  refine ht.trans_lt ?_
  rw [hr, ← add_div, ← mul_div_assoc, lt_div_iff₀ (by positivity), add_mul,
    div_mul_cancel₀ _ (by positivity)]
  have hp : P * (H ^ 62 + H ^ 59) ≤ H ^ 72 / 2 :=
    polynomial_le (n := 70) hH hP (by decide) (by decide)
  linarith only [he, hp, pow_pos hH₀ 72]

/-- Tang and Lim (2026), arXiv:2612.27844, equation (32). -/
noncomputable def shift (H q : ℝ) (l : ℕ) : ℝ := ((l : ℝ) - 1) * H ^ 72 / q ^ 2

theorem shift_index_eq (hH : 0 < H) (hq : 0 < q)
    (h : |shift H q l - shift H q l'| < H ^ 72 / q ^ 2) : l = l' := by
  rw [shift, shift, ← sub_div, ← sub_mul, sub_sub_sub_cancel_right, abs_div, abs_mul,
    abs_of_pos (pow_pos hH 72), abs_of_pos (pow_pos hq 2),
    div_lt_div_iff_of_pos_right (by positivity), mul_lt_iff_lt_one_left (by positivity)] at h
  by_contra hne
  have hlow : (1 : ℤ) ≤ |(l : ℤ) - l'| := Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
  exact h.not_ge (by exact_mod_cast hlow)

/-- Tang and Lim (2026), arXiv:2612.27844, Lemma 8, equations (37)–(39). -/
theorem recover_indices {ι : Type*} {j j' : ι}
    (hB : 16 ≤ B) (hW : 1 < W) (hHW : H = W ^ (1 / 100 : ℝ)) (hH : 8 ≤ H)
    (hq : 0 < q) (hqH : q ≤ H ^ (26 * m)) (hm : W ^ m ≤ B) (he : e ≤ (B ^ 35)⁻¹)
    (hP : P ≤ H) (hR : R ≤ H)
    (hgroup : j ≠ j' → (H ^ 29)⁻¹ / q ^ 2 ≤ δ ∧
      H ^ 90 * δ ≤ 2 * e + P * (H ^ 75 + H ^ 88) * δ)
    (hshift : j = j' → |shift H q l - shift H q l'| ≤
      e + R * (H ^ 62 / q ^ 2 + H ^ 98 * ((H ^ 39)⁻¹ / q ^ 2))) :
    j = j' ∧ l = l' := by
  have hs := mul_sq_le hB (sq_le hW hHW hq hqH hm) he
  obtain ⟨h₁, h₂⟩ := negligible hB (show 1 ≤ H by linarith only [hH]) hs
  have hj : j = j' := by
    by_contra hne
    obtain ⟨hδ, hle⟩ := hgroup hne
    exact (separation_lt hH hq hP h₁ hδ).not_ge hle
  exact ⟨hj, shift_index_eq (by linarith only [hH]) hq (abs_sub_lt hH hq hR h₂ (hshift hj))⟩

end Optimlib.TranslationError
