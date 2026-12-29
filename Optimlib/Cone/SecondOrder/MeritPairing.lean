/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.MeritDerivative

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

private theorem norm_sub_add_sq_le_two_mul_inner {a b c : V}
    (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 ≤ ‖c‖ ^ 2) :
    ‖c - (a + b)‖ ^ 2 ≤ 2 * ⟪a - c, b - c⟫ := by
  rw [norm_sub_sq_real, norm_add_sq_real, inner_add_right, inner_sub_left, inner_sub_right,
    inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm a c]
  linarith only [h]

variable [FiniteDimensional ℝ E]

/-- Euler's identity for the merit (Chen and Tseng, 2005, Lemma 6(a), equation (33)). -/
theorem inner_socFBGradX_add_inner_socFBGradY (x y : V) :
    ⟪x, socFBGradX x y⟫ + ⟪y, socFBGradY x y⟫ = ‖socFischerBurmeister x y‖ ^ 2 := by
  rw [socFBGradX, socFBGradY, inner_sub_right, inner_sub_right, sub_add_sub_comm,
    ← socJordanProduct_inner, ← socJordanProduct_inner, ← inner_add_left, ← socSquare,
    ← socSquare, ← socSquare_socFBRoot, socSquare, socJordanProduct_inner,
    (socFBAux_spec x y).1, ← inner_add_left, ← inner_sub_left, ← socFischerBurmeister_eq,
    real_inner_self_eq_norm_sq]

/-- Lower bound from the Jordan square inequality, valid also at singular roots. -/
private theorem socFBAux_product_norm_sq_le (x y : V) :
    ‖socJordanProduct (socFBAux x y) (socFischerBurmeister x y)‖ ^ 2 ≤
      2 * ⟪socFBGradX x y, socFBGradY x y⟫ := by
  have h := socJordanProduct_norm_sq_add_le (socFBRoot_mem x y) (socSquare_socFBRoot x y)
    (socFBAux x y)
  rw [(socFBAux_spec x y).1] at h
  have hs (w : V) : socJordanMul (socFBAux x y) w = socJordanProduct w (socFBAux x y) :=
    socJordanProduct_comm _ _
  rw [← socJordanMul_apply, socFischerBurmeister_eq, map_sub, map_add, hs, hs, hs,
    (socFBAux_spec x y).1]
  exact norm_sub_add_sq_le_two_mul_inner h

/-- The two partial gradients have nonnegative inner product (Chen and Tseng, 2005,
Lemma 6(b), equation (34)). -/
theorem inner_socFBGrad_nonneg (x y : V) : 0 ≤ ⟪socFBGradX x y, socFBGradY x y⟫ := by
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (socFBAux_product_norm_sq_le x y))
    (by norm_num)

/-- Equality in (34) holds exactly at a zero of the Fischer–Burmeister function. -/
theorem inner_socFBGrad_eq_zero_iff (x y : V) :
    ⟪socFBGradX x y, socFBGradY x y⟫ = 0 ↔ socFischerBurmeister x y = 0 := by
  constructor
  · intro h
    have hp := socFBAux_product_norm_sq_le x y
    rw [h, mul_zero, sq_nonpos_iff, norm_eq_zero] at hp
    -- Pair the auxiliary equation with the residual instead of inverting the root.
    rw [← inner_self_eq_zero (𝕜 := ℝ), ← (socFBAux_spec x y).1, socJordanProduct_inner,
      (socFBAux_spec x y).1, hp, inner_zero_right]
  · intro h
    have hz : socJordanProduct (socFBRoot x y) 0 = socFischerBurmeister x y := by
      rw [h, ← socJordanMul_apply, map_zero]
    rw [socFBGradX, (socFBRoot_mul_unique (socFBAux_spec x y).1 hz).1, h,
      ← socJordanMul_apply, map_zero, sub_zero, inner_zero_left]

/-- Away from complementarity the two partial gradients have positive inner product. -/
theorem inner_socFBGrad_pos_iff (x y : V) :
    0 < ⟪socFBGradX x y, socFBGradY x y⟫ ↔ socFischerBurmeister x y ≠ 0 := by
  rw [lt_iff_le_and_ne', and_iff_right (inner_socFBGrad_nonneg x y),
    ne_eq, inner_socFBGrad_eq_zero_iff]

end Optimlib
