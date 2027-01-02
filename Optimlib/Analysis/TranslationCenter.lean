module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

variable {r k H x y : ℝ}

/-- Tang and Lim (2026), arXiv:2612.27844, §4.1, after (28). -/
noncomputable def center (r k x : ℝ) : ℝ :=
  r + ((⌊(x - r) / k⌋ : ℝ) + 1 / 2) * k

private theorem abs_sub_center_le {d : ℝ} (hk : 0 < k)
    (hx : ∀ z : ℤ, d ≤ |x - (r + (z : ℝ) * k)|) :
    |x - center r k x| ≤ k / 2 - d := by
  have hl := (le_div_iff₀ hk).mp (Int.floor_le ((x - r) / k))
  have hr := (div_lt_iff₀ hk).mp (Int.lt_floor_add_one ((x - r) / k))
  have ha := hx ⌊(x - r) / k⌋
  have hb := hx (⌊(x - r) / k⌋ + 1)
  rw [abs_of_nonneg (sub_nonneg.mpr (le_sub_iff_add_le'.mp hl))] at ha
  rw [Int.cast_add, Int.cast_one,
    abs_of_nonpos (sub_nonpos.mpr (sub_lt_iff_lt_add'.mp hr).le)] at hb
  unfold center
  exact abs_le.mpr ⟨by linarith only [ha], by linarith only [hb]⟩

/-- Tang and Lim (2026), arXiv:2612.27844, §4.1, after (28). -/
theorem abs_sub_center (hk : 0 < k) (r x : ℝ) : |x - center r k x| ≤ k / 2 := by
  simpa only [sub_zero] using abs_sub_center_le (r := r) (x := x) hk (fun _ => abs_nonneg _)

private theorem center_gap_of_lt (hk : 0 < k) (hH : 0 < H)
    (hx : ∀ z : ℤ, k / H ≤ |x - (r + (z : ℝ) * k)|)
    (hy : ∀ z : ℤ, k / H ≤ |y - (r + (z : ℝ) * k)|)
    (hlt : ⌊(y - r) / k⌋ < ⌊(x - r) / k⌋) :
    max (k ^ 2 / H) ((x - y) ^ 2 / 2) ≤ (x - y) * (center r k x - center r k y) := by
  have hsep : k ≤ center r k x - center r k y := by
    have hle : (⌊(y - r) / k⌋ : ℝ) + 1 ≤ ⌊(x - r) / k⌋ := by
      exact_mod_cast Int.add_one_le_of_lt hlt
    unfold center
    linarith only [mul_le_mul_of_nonneg_right hle hk.le]
  obtain ⟨hxl, hxu⟩ := abs_le.mp (abs_sub_center_le hk hx)
  obtain ⟨hyl, hyu⟩ := abs_le.mp (abs_sub_center_le hk hy)
  have hd := (div_pos hk hH).le
  have hxy : k / H ≤ x - y := by linarith only [hxl, hyu, hsep, hd]
  have hhalf : (x - y) / 2 ≤ center r k x - center r k y := by
    linarith only [hxu, hyl, hsep, hd]
  refine max_le ?_ ?_
  · rw [sq, mul_div_right_comm]
    exact mul_le_mul hxy hsep hk.le (hd.trans hxy)
  · rw [sq, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hhalf (hd.trans hxy)

/-- Tang and Lim (2026), arXiv:2612.27844, Appendix C.3, scalar bound before (110). -/
theorem center_gap (hk : 0 < k) (hH : 0 < H)
    (hx : ∀ z : ℤ, k / H ≤ |x - (r + (z : ℝ) * k)|)
    (hy : ∀ z : ℤ, k / H ≤ |y - (r + (z : ℝ) * k)|)
    (hne : center r k x ≠ center r k y) :
    max (k ^ 2 / H) ((x - y) ^ 2 / 2) ≤ (x - y) * (center r k x - center r k y) := by
  have hfloor : ⌊(x - r) / k⌋ ≠ ⌊(y - r) / k⌋ := fun h => hne (by rw [center, center, h])
  rcases lt_or_gt_of_ne hfloor with h | h
  · rw [← neg_sub y x, ← neg_sub (center r k y) (center r k x), neg_sq, neg_mul_neg]
    exact center_gap_of_lt hk hH hy hx h
  · exact center_gap_of_lt hk hH hx hy h

end Optimlib.TranslationCount
