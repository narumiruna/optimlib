module

public import Optimlib.Cone.PositiveSemidefinite.TranslationFrame
public import Optimlib.Cone.PositiveSemidefinite.TranslationStability
import Optimlib.Cone.PositiveSemidefinite.TranslationDualBound
import Optimlib.Analysis.TranslationCover
import Optimlib.Analysis.TranslationSpan

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open RationalSubspace Real
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)} {W N : ℝ} {q : ℕ}

local notation "X" => EuclideanSpace ℝ ι

private theorem transfer {a x v : X} {H q N : ℝ} (hH : 1 ≤ H) (hN : 0 < N) (hNH : 2 * N ≤ H)
    (hq : 0 < q) (hx : ‖x - a‖ ≤ 2 * N * ((H ^ 14)⁻¹ / q))
    (hv : ‖v‖ ≤ N / 2 * H ^ 29) (ha : |⟪a,v⟫| ≤ N / 2 * H ^ 31 / q) :
    |⟪x,v⟫| ≤ N * H ^ 31 / q := by
  have hh := zero_lt_one.trans_le hH
  have h := (abs_real_inner_le_norm (x - a) v).trans
    (mul_le_mul hx hv (norm_nonneg _) (by positivity))
  rw [inner_sub_left] at h
  have h₁ : 2 * N * ((H ^ 14)⁻¹ / q) * (N / 2 * H ^ 29) ≤ N / 2 * H ^ 31 / q := by
    have hn := hNH.trans (le_self_pow₀ hH (by decide : (16 : ℕ) ≠ 0))
    calc
      _ = (2 * N) * (N / 2 * H ^ 15 / q) := by field_simp
      _ ≤ H ^ 16 * (N / 2 * H ^ 15 / q) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = _ := by ring
  refine (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub ⟪x,v⟫ ⟪a,v⟫)).trans
    ((add_le_add (h.trans h₁) ha).trans_eq ?_)
  ring

local notation "H" => W ^ (1 / 100 : ℝ)

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (107). -/
theorem Stable.frame {a e : X} {S : Set X} (h : Stable W E) (hE : IsRational E)
    (hw : Scale W N) (hd : 10 * (Fintype.card ι : ℝ) ^ 2 ≤ N) (hq : 1 ≤ q)
    (he : Direction E (N * (H) ^ 3) e) (ha : Normalized E e a)
    (hmin : ∀ t : ℕ, 1 ≤ t → t < q → ¬ Close H E a t)
    (hs : ∀ x ∈ S, ‖x - a‖ ≤ 2 * N * (((H) ^ 14)⁻¹ / q)) :
    Nonempty (Frame E S N H q) := by
  have hN : 0 < N := by linarith only [hw.poly]
  have hH : 1 ≤ H := by linarith only [hw.eight]
  have hh := zero_lt_one.trans_le hH
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hb : N * (H) ^ 3 ≤ (H) ^ 4 / 4 := by
    rw [pow_succ _ 3]
    linarith only [mul_le_mul_of_nonneg_left
      (show 4 * N ≤ H by linarith only [hw.room, hN]) (show 0 ≤ (H) ^ 3 by positivity)]
  have he' : Direction E ((H) ^ 4 / 4) e := ⟨he.1, he.2.1.trans hb, he.2.2⟩
  have hsep := weighted_separation hw.width hw.eight hE h he' ha hq hmin
  obtain ⟨v, hv, hex⟩ := bounded_span (E := E) (a := a) (r := ((H) ^ 29)⁻¹)
    (s := q * ((H) ^ 31)⁻¹) (D := N / 10) (by positivity) (by positivity) (by positivity) (by
      intro x hx
      obtain ⟨y, hy, hi, hl, hr⟩ := weighted_cover (by positivity) (by positivity) hsep hx
      exact ⟨y, hy, hi, hl.trans (by linarith only [hd]), hr.trans (by linarith only [hd])⟩)
  have hb (i : ι) : ‖v i‖ ≤ N / 2 * (H) ^ 29 := by
    have hl := (hv i).2.2.1
    rw [inv_mul_le_iff₀ (by positivity)] at hl
    exact hl.trans_eq (by ring)
  refine ⟨⟨v, fun i => ⟨(hv i).2.1, (hb i).trans (mul_le_mul_of_nonneg_right (by linarith)
    (by positivity)), orthogonal_of_residual_eq (hv i).1⟩, ?_, hex⟩⟩
  intro i x hx
  refine transfer hH hN (by linarith only [hw.room, hN]) hq'
    (hs x hx) (hb i) ?_
  have h₁ := (hv i).2.2.2
  rw [mul_right_comm, mul_inv_le_iff₀ (by positivity)] at h₁
  rw [le_div_iff₀' hq']
  exact h₁.trans_eq (by ring)

end Optimlib.TranslationCount
