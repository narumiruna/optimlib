/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section MeritPairing

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- Coincident positive inputs need not give a zero pairing. -/
theorem fbGrad_pairing_positive :
    let e := socUnit ℝ
    0 < ⟪socFBGradX e e, socFBGradY e e⟫ := by
  refine lt_of_le_of_ne (inner_socFBGrad_nonneg _ _) (Ne.symm ?_)
  rw [ne_eq, inner_socFBGrad_eq_zero_iff]
  simp [socFischerBurmeister_eq_zero_iff, socUnit]

/-- Strict positivity fails for two nonzero complementary boundary points. -/
theorem fbGrad_pairing_zero :
    let x := vec (1, 1)
    let y := vec (1, -1)
    ⟪socFBGradX x y, socFBGradY x y⟫ = 0 := by
  rw [inner_socFBGrad_eq_zero_iff, socFischerBurmeister_eq_zero_iff]
  norm_num [WithLp.prod_inner_apply, Real.inner_apply]

/-- At a singular root, the Euler pairing is twice the merit, not the merit. -/
theorem fbGrad_pairing_singular :
    let x := vec (-1, -1)
    socLambdaMin (socFBRoot x 0) = 0 ∧ ⟪x, socFBGradX x 0⟫ = 8 ∧
      0 < ⟪socFBGradX x 0, socFBGradY x 0⟫ := by
  intro x
  have hr : socFBRoot x 0 = vec (1, 1) := by
    apply socJordanSqrt_unique (by simp)
    apply WithLp.ofLp_injective
    norm_num [x, socSquare, socJordanProduct]
  refine ⟨by norm_num [hr, socLambdaMin], ?_, ?_⟩
  · have h := inner_socFBGradX_add_inner_socFBGradY x 0
    rw [inner_zero_left, add_zero, socFischerBurmeister_eq, hr, WithLp.prod_norm_sq_eq_of_L2] at h
    norm_num [x] at h ⊢
    exact h
  · rw [inner_socFBGrad_pos_iff]
    norm_num [socFischerBurmeister_eq_zero_iff, x]

local notation "vec₃" => (WithLp.toLp 2 : ℝ × V → WithLp 2 (ℝ × V))

/-- Orthogonal inputs outside the cone give a positive pairing even though the two
gradients are not parallel. -/
theorem fbGrad_pairing_nonparallel :
    let x := vec₃ (0, vec (3, 0))
    let y := vec₃ (0, vec (0, 4))
    ⟪x, y⟫ = 0 ∧ 0 < ⟪socFBGradX x y, socFBGradY x y⟫ ∧
      ∀ t : ℝ, socFBGradX x y ≠ t • socFBGradY x y := by
  intro x y
  refine ⟨by norm_num [x, y, WithLp.prod_inner_apply], ?_, ?_⟩
  · rw [inner_socFBGrad_pos_iff, ne_eq, socFischerBurmeister_eq_zero_iff]
    norm_num [x]
  · have hr : socFBRoot x y = vec₃ (5, 0) := by
      apply socJordanSqrt_unique (by norm_num)
      apply WithLp.ofLp_injective
      norm_num [x, y, socSquare, socJordanProduct, WithLp.prod_inner_apply]
    have hf := congrArg (fun w : WithLp 2 (ℝ × V) => w.fst) (socFBAux_spec x y).1
    rw [socFischerBurmeister_eq, hr] at hf
    norm_num [socJordanProduct, x, y] at hf
    have h₁ : (socFBAux x y).fst = 1 := by linarith only [hf]
    intro t ht
    have ha := congrArg (fun w : WithLp 2 (ℝ × V) => w.snd.fst) ht
    have hb := congrArg (fun w : WithLp 2 (ℝ × V) => w.snd.snd) ht
    norm_num [socFBGradX, socFBGradY, socFischerBurmeister_eq, hr, h₁, x, y] at ha hb
    linarith only [ha, hb]

end MeritPairing

end Optimlib.Examples

#print axioms Optimlib.inner_socFBGradX_add_inner_socFBGradY
#print axioms Optimlib.inner_socFBGrad_nonneg
#print axioms Optimlib.inner_socFBGrad_eq_zero_iff
#print axioms Optimlib.inner_socFBGrad_pos_iff
#print axioms Optimlib.Examples.fbGrad_pairing_positive
#print axioms Optimlib.Examples.fbGrad_pairing_zero
#print axioms Optimlib.Examples.fbGrad_pairing_singular
#print axioms Optimlib.Examples.fbGrad_pairing_nonparallel
