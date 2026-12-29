/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Optimlib.Cone.SecondOrder.MeritAuxiliary
public import Optimlib.Cone.SecondOrder.MeritRoot

/-!
# Derivative of the Fischer–Burmeister merit

We pair the square-root equation with an auxiliary vector. This eliminates the linear
term in the root displacement without differentiating the root, even at singular points.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Asymptotics

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

private theorem inner_socSquare_sub (h a b : V) :
    ⟪h, socSquare (b - a)⟫ =
      ⟪h, socSquare b⟫ - ⟪h, socSquare a⟫ - 2 * ⟪socJordanProduct a h, b - a⟫ := by
  have he := congrArg (inner ℝ h) (socSquare_add a (b - a))
  rw [add_sub_cancel, inner_add_right, inner_add_right, real_inner_smul_right,
    ← socJordanProduct_inner_right] at he
  linarith

private theorem socFBMerit_remainder {x y h : V}
    (hh : socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y) (u v : V) :
    socFBMerit u v - socFBMerit x y -
      (⟪socJordanProduct x h - socFischerBurmeister x y, u - x⟫ +
        ⟪socJordanProduct y h - socFischerBurmeister x y, v - y⟫) =
    (1 / 2 : ℝ) * (⟪h, socSquare (u - x)⟫ + ⟪h, socSquare (v - y)⟫ -
      ⟪h, socSquare (socFBRoot u v - socFBRoot x y)⟫ +
      ‖socFischerBurmeister u v - socFischerBurmeister x y‖ ^ 2) := by
  have hd : socFBRoot u v - socFBRoot x y =
      socFischerBurmeister u v - socFischerBurmeister x y + ((u - x) + (v - y)) := by
    rw [socFischerBurmeister_eq, socFischerBurmeister_eq]
    abel
  rw [inner_socSquare_sub, inner_socSquare_sub, inner_socSquare_sub, socSquare_socFBRoot,
    socSquare_socFBRoot, hh, hd, norm_sub_sq_real, ← real_inner_comm (socFischerBurmeister u v)]
  simp only [socFBMerit, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_self_eq_norm_sq]
  ring

private theorem inner_socSquare_isLittleO {p : V × V} {f : V × V → V}
    (h : V) (hf : f =O[𝓝 p] fun q => q - p) :
    (fun q => ⟪h, socSquare (f q)⟫) =o[𝓝 p] fun q => q - p := by
  refine IsBigO.trans_isLittleO ?_
    ((hf.norm_norm.pow 2).trans_isLittleO (isLittleO_pow_sub_sub p (by decide)))
  refine IsBigO.of_bound ‖socJordanMul h‖ (Filter.Eventually.of_forall fun q => ?_)
  rw [socSquare, ← socJordanProduct_inner, Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((socJordanMul h).le_opNorm _) (norm_nonneg _))

/-- Any solution of the auxiliary equation gives the derivative of the merit,
including when Jordan multiplication by the root is singular. -/
theorem hasFDerivAt_socFBMerit_of_mul_eq {x y h : V}
    (hh : socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y) :
    HasFDerivAt (fun p : V × V => socFBMerit p.1 p.2)
      ((innerSL ℝ (socJordanProduct x h - socFischerBurmeister x y)).coprod
        (innerSL ℝ (socJordanProduct y h - socFischerBurmeister x y))) (x, y) := by
  have hx : (fun p : V × V => p.1 - x) =O[𝓝 (x, y)] fun p => p - (x, y) :=
    isBigO_fst_prod
  have hy : (fun p : V × V => p.2 - y) =O[𝓝 (x, y)] fun p => p - (x, y) :=
    isBigO_snd_prod
  have hz := socFBRoot_sub_isBigO x y
  have hφ : (fun p : V × V => socFischerBurmeister p.1 p.2 - socFischerBurmeister x y)
      =O[𝓝 (x, y)] fun p => p - (x, y) := by
    refine (hz.sub (hx.add hy)).congr_left fun p => ?_
    rw [socFischerBurmeister_eq, socFischerBurmeister_eq]
    abel
  have hs := ((inner_socSquare_isLittleO h hx).add (inner_socSquare_isLittleO h hy)).sub
    (inner_socSquare_isLittleO h hz)
  have hr := (hφ.norm_norm.pow 2).trans_isLittleO (isLittleO_pow_sub_sub (x, y) (by decide))
  refine HasFDerivAt.of_isLittleO (((hs.add hr).const_mul_left (1 / 2)).congr_left fun p => ?_)
  exact (socFBMerit_remainder hh p.1 p.2).symm

variable [FiniteDimensional ℝ E]

/-- A bounded solution of the auxiliary equation for the merit gradient. -/
def socFBAux (x y : V) : V := (exists_socFBRoot_mul_eq x y).choose

theorem socFBAux_spec (x y : V) :
    socJordanProduct (socFBRoot x y) (socFBAux x y) = socFischerBurmeister x y ∧
      ‖socFBAux x y‖ ≤ 3 :=
  (exists_socFBRoot_mul_eq x y).choose_spec

/-- Partial gradient of the Fischer–Burmeister merit in the first argument. -/
def socFBGradX (x y : V) : V :=
  socJordanProduct x (socFBAux x y) - socFischerBurmeister x y

/-- Partial gradient of the Fischer–Burmeister merit in the second argument. -/
def socFBGradY (x y : V) : V :=
  socJordanProduct y (socFBAux x y) - socFischerBurmeister x y

/-- The merit is differentiable everywhere (Chen and Tseng, Proposition 1(b)). -/
theorem hasFDerivAt_socFBMerit (x y : V) :
    HasFDerivAt (fun p : V × V => socFBMerit p.1 p.2)
      ((innerSL ℝ (socFBGradX x y)).coprod (innerSL ℝ (socFBGradY x y))) (x, y) :=
  hasFDerivAt_socFBMerit_of_mul_eq (socFBAux_spec x y).1

end

end Optimlib
