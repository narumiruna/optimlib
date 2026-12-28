/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section MeritDerivative

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "S" => WithLp 2 (ℝ × Ray)
local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- In the scalar case, the two gradients reduce to the ordinary FB merit formulas.
At the origin, both expressions are zero by the convention for division by zero. -/
theorem fbMerit_grad_fin_zero (a b : ℝ) :
    let x : S := WithLp.toLp 2 (a, 0)
    let y : S := WithLp.toLp 2 (b, 0)
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    let φ := r - a - b
    socFBGradX x y = WithLp.toLp 2 ((a / r - 1) * φ, 0) ∧
      socFBGradY x y = WithLp.toLp 2 ((b / r - 1) * φ, 0) := by
  intro x y r φ
  have hr : socFBRoot x y = WithLp.toLp 2 (r, 0) := by
    rw [socFBRoot, socJordanSqrt, socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _)]
    simp [x, y, r]
  have hp : socFischerBurmeister x y = WithLp.toLp 2 (φ, 0) := by
    rw [socFischerBurmeister_eq, hr]
    apply WithLp.ofLp_injective
    simp [x, y, φ, sub_add_eq_sub_sub]
  let h : S := WithLp.toLp 2 (φ / r, 0)
  have hh : socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y := by
    rw [hr, hp]
    apply WithLp.ofLp_injective
    simp [h, socJordanProduct]
    by_cases hz : r = 0
    · have he : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
      rw [hz] at he
      have ha : a = 0 := by nlinarith [sq_nonneg b]
      have hb : b = 0 := by nlinarith [sq_nonneg a]
      simp [φ, hz, ha, hb]
    exact mul_div_cancel₀ _ hz
  obtain ⟨hx, hy⟩ := socFBRoot_mul_unique (socFBAux_spec x y).1 hh
  rw [socFBGradX, socFBGradY, hx, hy, hp]
  constructor <;> apply WithLp.ofLp_injective <;> simp [x, y, h, socJordanProduct] <;> ring

theorem fbMerit_deriv_origin :
    HasFDerivAt (fun p : V × V => socFBMerit p.1 p.2) (0 : V × V →L[ℝ] ℝ) (0, 0) := by
  have hp : socFischerBurmeister (0 : V) 0 = 0 := by simp [socFischerBurmeister_eq_zero_iff]
  have hd := hasFDerivAt_socFBMerit (0 : V) 0
  have he : socFBGradX (0 : V) 0 = 0 := by simp [socFBGradX, hp, socJordanProduct]
  have hf : socFBGradY (0 : V) 0 = 0 := he
  rw [he, hf] at hd
  convert hd using 1
  apply ContinuousLinearMap.ext
  intro p
  simp

/-- A nonzero singular root with nonzero residual: the auxiliary equation does
not need an inverse, even though the derivative here is nonzero. -/
theorem fbMerit_deriv_singular :
    HasFDerivAt (fun p : V × V => socFBMerit p.1 p.2)
      ((innerSL ℝ (vec (-4, -4))).coprod (innerSL ℝ (vec (-2, -2)))) (vec (-1, -1), 0) := by
  have hr : socFBRoot (vec (-1, -1)) 0 = vec (1, 1) := by
    apply socJordanSqrt_unique (by simp)
    apply WithLp.ofLp_injective
    norm_num [socSquare, socJordanProduct]
  have hp : socFischerBurmeister (vec (-1, -1)) 0 = vec (2, 2) := by
    rw [socFischerBurmeister_eq, hr]
    apply WithLp.ofLp_injective
    norm_num
  have hd := hasFDerivAt_socFBMerit_of_mul_eq
    (x := vec (-1, -1)) (y := 0) (h := vec (2, 0)) (by
      rw [hr, hp]
      apply WithLp.ofLp_injective
      norm_num [socJordanProduct])
  rw [hp] at hd
  convert hd using 2 <;> congr 1 <;> apply WithLp.ofLp_injective <;>
    norm_num [socJordanProduct]

end MeritDerivative

end Optimlib.Examples

#print axioms Optimlib.hasFDerivAt_socFBMerit_of_mul_eq
#print axioms Optimlib.socFBAux
#print axioms Optimlib.socFBAux_spec
#print axioms Optimlib.socFBGradX
#print axioms Optimlib.socFBGradY
#print axioms Optimlib.hasFDerivAt_socFBMerit
#print axioms Optimlib.Examples.fbMerit_grad_fin_zero
#print axioms Optimlib.Examples.fbMerit_deriv_origin
#print axioms Optimlib.Examples.fbMerit_deriv_singular
