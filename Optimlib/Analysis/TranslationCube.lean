module

public import Optimlib.Analysis.TranslationGroups
public import Optimlib.Analysis.TranslationProjection

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

/-- Tang and Lim, arXiv:2612.27844, §4.1, after (28). -/
noncomputable def cube (E : Submodule ℝ (ι → ℝ)) (r k : ℝ) (x : X) : X :=
  residual E (WithLp.toLp 2 fun i => center r k (x i))

variable {E : Submodule ℝ (ι → ℝ)} {r k H : ℝ} {x y : EuclideanSpace ℝ ι}

private theorem norm_sub_le_sum {s : ι → ℝ} (h : ∀ i, |x i - y i| ≤ s i) :
    ‖x - y‖ ≤ ∑ i, s i := by
  refine le_trans ?_ (sum_le_sum fun i _ => h i)
  apply le_of_sq_le_sq _ (sum_nonneg fun _ _ => abs_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _

/-- Tang and Lim, arXiv:2612.27844, §4.1, after (28). -/
theorem cube_dist (hx : residual E x = x) (hk : 0 < k) (r : ℝ) :
    ‖x - cube E r k x‖ ≤ (Fintype.card ι : ℝ) * k := by
  let c : X := WithLp.toLp 2 fun i => center r k (x i)
  calc
    ‖x - cube E r k x‖ = ‖residual E (x - c)‖ := by
      unfold residual at hx ⊢
      rw [map_sub, hx]
      rfl
    _ ≤ ‖x - c‖ := Submodule.norm_starProjection_apply_le _ _
    _ ≤ ∑ _ : ι, k := norm_sub_le_sum fun i =>
      (abs_sub_center hk r (x i)).trans (half_le_self hk.le)
    _ = _ := by simp

private theorem abs_sub_le_of_center_eq {a b : ℝ} (hk : 0 < k)
    (he : center r k a = center r k b) : |a - b| ≤ k := by
  have hb : |center r k a - b| ≤ k / 2 := by
    rw [he, abs_sub_comm]
    exact abs_sub_center hk r b
  exact ((abs_sub_le a _ b).trans (add_le_add (abs_sub_center hk r a) hb)).trans_eq (add_halves _)

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, after (107). -/
theorem cube_close (hk : 0 < k) (he : ∀ i, center r k (x i) = center r k (y i)) :
    ‖x - y‖ ≤ (Fintype.card ι : ℝ) * k := by
  calc
    _ ≤ ∑ _ : ι, k := norm_sub_le_sum fun i => abs_sub_le_of_center_eq hk (he i)
    _ = _ := by simp

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, cube estimates before (110). -/
theorem cube_gap (hx : residual E x = x) (hy : residual E y = y) (hk : 0 < k) (hH : 0 < H)
    (hi : ∀ i, Interior r k H (x i)) (hj : ∀ i, Interior r k H (y i)) :
    let t := ⟪x - y, cube E r k x - cube E r k y⟫
    0 ≤ t ∧ ((∃ i, center r k (x i) ≠ center r k (y i)) → k ^ 2 / H ≤ t) ∧
      ‖x - y‖ ≤ (Fintype.card ι : ℝ) * k + 2 * t / k := by
  let d (i : ι) := (x i - y i) * (center r k (x i) - center r k (y i))
  have ht : ⟪x - y, cube E r k x - cube E r k y⟫ = ∑ i, d i := by
    unfold cube residual
    unfold residual at hx hy
    rw [← map_sub, ← Submodule.inner_starProjection_left_eq_right, map_sub, hx, hy,
      PiLp.inner_apply]
    simp only [PiLp.sub_apply, Real.inner_apply, d]
  dsimp only
  rw [ht]
  have gap (i : ι) (h : center r k (x i) ≠ center r k (y i)) :
      k ^ 2 / H ≤ d i ∧ (x i - y i) ^ 2 / 2 ≤ d i :=
    max_le_iff.mp (center_gap hk hH (hi i) (hj i) h)
  have hn (i : ι) : 0 ≤ d i := by
    by_cases h : center r k (x i) = center r k (y i)
    · simp [d, h]
    · exact (div_nonneg (sq_nonneg _) hH.le).trans (gap i h).1
  refine ⟨sum_nonneg fun i _ => hn i, ?_, ?_⟩
  · rintro ⟨i, h⟩
    exact (gap i h).1.trans (single_le_sum (fun j _ => hn j) (mem_univ i))
  · calc
      _ ≤ ∑ i, (k + 2 * d i / k) := by
        apply norm_sub_le_sum
        intro i
        rcases le_or_gt |x i - y i| k with h | h
        · exact le_add_of_le_of_nonneg h (div_nonneg (mul_nonneg zero_le_two (hn i)) hk.le)
        have hne : center r k (x i) ≠ center r k (y i) :=
          fun he => h.not_ge (abs_sub_le_of_center_eq hk he)
        apply le_add_of_nonneg_of_le hk.le
        rw [le_div_iff₀ hk]
        refine (mul_le_mul_of_nonneg_left h.le (abs_nonneg _)).trans ?_
        rw [← sq, sq_abs]
        exact (div_le_iff₀' zero_lt_two).mp (gap i hne).2
      _ = _ := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← mul_sum]

end Optimlib.TranslationCount
