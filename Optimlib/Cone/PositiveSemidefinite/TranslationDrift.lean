module

public import Optimlib.Cone.PositiveSemidefinite.TranslationSite
import Optimlib.Analysis.TranslationComparison

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

/-- Tang and Lim, arXiv:2612.27844, Appendix C.3, (109)–(110). -/
theorem site_comparison {E : Submodule ℝ (ι → ℝ)} {F : Submodule ℝ (κ → ℝ)}
    {W N r : ℝ} {q : ℕ} {b : Bool} {x x' : X} {y y' : Y}
    (hw : Scale W N) (hq : 1 ≤ q)
    (hE : RationalSubspace.IsRational E) (hF : RationalSubspace.IsRational F)
    (hs : Stable W E) (ht : Stable W F)
    (hi : (Fintype.card ι : ℝ) ≤ N) (hj : (Fintype.card κ : ℝ) ≤ N)
    (hx : residual E x = x) (hx' : residual E x' = x')
    (hy : residual F y = y) (hy' : residual F y' = y')
    (h₁ : Inside E W r q b x) (h₂ : Inside E W r q b x')
    (h₃ : Inside F W r q (!b) y) (h₄ : Inside F W r q (!b) y')
    (hne : ¬ (Same E W r q b x x' ∧ Same F W r q (!b) y y')) :
    let H := W ^ (1 / 100 : ℝ)
    let δ := ⟪x - x', site E W r q b x - site E W r q b x'⟫ +
      ⟪site F W r q (!b) y - site F W r q (!b) y', y - y'⟫
    (H ^ 29)⁻¹ / (q : ℝ) ^ 2 ≤ δ ∧
      2 * ((N ^ 3 * H ^ 60 / q) * (‖x - x'‖ + ‖y - y'‖) +
        H ^ 98 * (radius H N q (!b) * ‖x - x'‖ + radius H N q b * ‖y - y'‖)) ≤
        H * (H ^ 75 + H ^ 88) * δ := by
  intro H δ
  have hH : 0 < H := by linarith only [hw.eight]
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  obtain ⟨hx₀, hxg, hxd⟩ := site_gap hs hE hw hi hq hx hx' h₁ h₂
  have hygap := site_gap ht hF hw hj hq hy hy' h₃ h₄
  rw [real_inner_comm] at hygap
  obtain ⟨hy₀, hyg, hyd⟩ := hygap
  have hδ : (H ^ 29)⁻¹ / (q : ℝ) ^ 2 ≤ δ := by
    by_cases he : Same E W r q b x x'
    · exact (hyg fun hf => hne ⟨he, hf⟩).trans (le_add_of_nonneg_left hx₀)
    · exact (hxg he).trans (le_add_of_nonneg_right hy₀)
  refine ⟨hδ, ?_⟩
  have ha : ‖x - x'‖ ≤ drift H N q δ b :=
    hxd.trans (drift_mono hH hq' _ (le_add_of_nonneg_right hy₀))
  have hb : ‖y - y'‖ ≤ drift H N q δ (!b) :=
    hyd.trans (drift_mono hH hq' _ (le_add_of_nonneg_left hx₀))
  cases b
  · rw [add_comm ‖x - x'‖, add_comm (radius _ _ _ _ * ‖x - x'‖)]
    exact compare_errors hw.poly hw.large hq' (norm_nonneg _) (norm_nonneg _) hδ hb ha
  · exact compare_errors hw.poly hw.large hq' (norm_nonneg _) (norm_nonneg _) hδ ha hb

theorem radius_product {W N : ℝ} {q : ℕ} (hw : Scale W N) (hq : 1 ≤ q) (b : Bool) :
    let H := W ^ (1 / 100 : ℝ)
    radius H N q b * radius H N q (!b) ≤ H / 2 * ((H ^ 39)⁻¹ / (q : ℝ) ^ 2) := by
  intro H
  have hH : 0 < H := by linarith only [hw.eight]
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  cases b <;> simp [radius] <;> field_simp <;> linarith only [hw.room, hw.eight]

end Optimlib.TranslationCount
