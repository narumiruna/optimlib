module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry
import Optimlib.Cone.PositiveSemidefinite.TranslationDirections
import Optimlib.Analysis.TranslationCover
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Real RationalSubspace
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)} {W N : ℝ} {n p : ℕ}

local notation "X" => EuclideanSpace ℝ ι
local notation "H" => W ^ (1 / 100 : ℝ)

structure Scale (W N : ℝ) : Prop where
  width : 1 < W
  poly : 4 ≤ N
  large : 1000 * N ^ 8 ≤ W ^ (1 / 100 : ℝ)

theorem scale_of_width (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W) : Scale W ((n : ℝ) ^ 20) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_lt_two.trans_le hn'
  refine ⟨(one_lt_pow₀ hn₁ (by decide)).trans_le hw, ?_, ?_⟩
  · exact (show (4 : ℝ) ≤ (n : ℝ) ^ 2 by nlinarith only [hn']).trans
      (pow_le_pow_right₀ hn₁.le (by decide))
  · refine le_trans ?_ (rpow_le_rpow (by positivity) hw (by norm_num))
    rw [← rpow_natCast_mul (Nat.cast_nonneg _), show (↑(100000 : ℕ) : ℝ) * (1 / 100) =
      ↑(1000 : ℕ) by norm_num, rpow_natCast, ← pow_mul]
    have h := (show (1000 : ℝ) ≤ 2 ^ 10 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hn' 10)
    refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hn₁.le (by decide)

theorem Scale.room (h : Scale W N) : 1000 * N ≤ H :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ (by linarith [h.poly]) (by decide : 8 ≠ 0))
    (by norm_num : (0 : ℝ) ≤ 1000)).trans h.large

theorem Scale.eight (h : Scale W N) : 8 ≤ H := by linarith only [h.room, h.poly]

theorem Scale.control (h : Scale W N) : 4 * N ^ 3 ≤ H := by
  have hN : 0 < N := by linarith only [h.poly]
  refine (mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith [h.poly]) (by decide : 3 ≤ 8))
    (by positivity) (by norm_num)).trans h.large

theorem Direction.residual_eq {e : X} {R : ℝ} (he : Direction E R e) : residual E e = e := by
  apply Submodule.starProjection_eq_self_iff.mpr
  rw [Submodule.mem_orthogonal']
  rintro _ ⟨z, hz, rfl⟩
  exact he.2.2 _ hz

theorem orthogonal_of_residual_eq {e : X} (he : residual E e = e) (z : X) (hz : z.ofLp ∈ E) :
    ⟪e, z⟫ = 0 :=
  (Submodule.mem_orthogonal' _ _).mp (Submodule.starProjection_eq_self_iff.mp he) z ⟨_, hz, rfl⟩

theorem Stable.cover (h : Stable W E) (hE : IsRational E) (hW : 1 < W)
    (x : X) (hx : residual E x = x) :
    ∃ y : X, Direction E ‖y‖ y ∧ ‖x - y‖ ≤ (Fintype.card ι : ℝ) ^ 2 * (H) ^ 3 := by
  have hH : 1 ≤ H := one_le_rpow hW.le (by norm_num)
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hsep (z : ι → ℤ) (hz : integerPoint z ∉ E) :
      ∃ v : X, residual E v = v ∧ v ≠ 0 ∧
        ((H) ^ 3)⁻¹ * ‖v‖ + 0 * |⟪(0 : X),v⟫| ≤ |⟪WithLp.toLp 2 (integerPoint z),v⟫| := by
    let y : X := WithLp.toLp 2 (integerPoint z)
    let v := residual E y
    have hv : residual E v = v := Submodule.starProjection_eq_self_iff.mpr
      (Submodule.starProjection_apply_mem _ _)
    have hnz : v ≠ 0 := by
      intro h
      have he := sub_residual_mem E y
      rw [show residual E y = 0 from h, sub_zero] at he
      exact hz he
    have ht := h.projected_lower hW hE (z := z) hnz
    have hlo : ((H) ^ 3)⁻¹ ≤ ‖v‖ := by
      rw [← rpow_mul_natCast (zero_lt_one.trans hW).le]
      rw [rpow_neg (zero_lt_one.trans hW).le] at ht
      norm_num at ht ⊢
      exact ht
    refine ⟨v, hv, hnz, ?_⟩
    have he := orthogonal_of_residual_eq hv _ (sub_residual_mem E y)
    rw [inner_sub_right, sub_eq_zero, real_inner_self_eq_norm_sq] at he
    rw [zero_mul, add_zero, real_inner_comm, show ⟪v, y⟫ = ‖v‖ ^ 2 from he,
      abs_of_nonneg (sq_nonneg _), sq]
    exact mul_le_mul_of_nonneg_right hlo (norm_nonneg _)
  obtain ⟨y, hy, hi, hl, -⟩ := weighted_cover (by positivity) le_rfl hsep hx
  rw [inv_mul_le_iff₀ (by positivity), mul_comm] at hl
  exact ⟨y, ⟨hi, le_rfl, orthogonal_of_residual_eq hy⟩, hl⟩

/-- Tang and Lim, arXiv:2612.27844, (23), Appendix C.1. -/
theorem Stable.directions (h : Stable W E) (hE : IsRational E)
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hι : Fintype.card ι = p) (hd : p ≤ n ^ 2) (hW : 1 < W) :
    ∃ e : Fin (2 * p) → X, (∀ i, Direction E ((n : ℝ) ^ 10 * (H) ^ 3) (e i)) ∧
      ∀ x : X, ∃ i, PenalizedMinimizer.distance x E ≤ ⟪e i, x⟫ := by
  have hH : 1 ≤ H := one_le_rpow hW.le (by norm_num)
  apply exists_directions hn hp hι hd hH
  intro x hx
  obtain ⟨y, hy, hl⟩ := h.cover hE hW x hx
  rw [hι] at hl
  refine ⟨y, hy, hl.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hd) _

end Optimlib.TranslationCount
