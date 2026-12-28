/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped Topology
open Asymptotics

namespace Optimlib.Examples

section MeritRoot

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "S" => WithLp 2 (ℝ × Ray)

/-- At a nonzero singular square the displacement still has first order. -/
theorem fbRoot_boundary_displacement :
    let x : V := WithLp.toLp 2 (1, 1)
    socLambdaMin (socSquare x) = 0 ∧
      (fun p : V × V => socFBRoot p.1 p.2 - x) =O[𝓝 (x, 0)] (fun p => p - (x, 0)) := by
  intro x
  refine ⟨by norm_num [socLambdaMin, x, Real.norm_eq_abs], ?_⟩
  have hx : socFBRoot x 0 = x := by
    apply socJordanSqrt_unique (by simp [x])
    simp [socSquare, socJordanProduct]
  simpa only [hx] using socFBRoot_sub_isBigO x 0

theorem fbRoot_fin_zero (a b : ℝ) :
    socFBRoot (WithLp.toLp 2 (a, (0 : Ray))) (WithLp.toLp 2 (b, 0)) =
      WithLp.toLp 2 (Real.sqrt (a ^ 2 + b ^ 2), 0) := by
  rw [socFBRoot, socJordanSqrt, socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _)]
  simp

theorem fbRoot_origin_lipschitz (p : S × S) :
    ‖socFBRoot p.1 p.2‖ ≤ 7 * ‖p‖ := by
  have h₀ : socFBRoot (0 : S) 0 = 0 := by
    change socFBRoot (WithLp.toLp 2 (0, (0 : Ray))) (WithLp.toLp 2 (0, 0)) =
      WithLp.toLp 2 (0, 0)
    simp [fbRoot_fin_zero]
  simpa [h₀] using lipschitzWith_iff_norm_sub_le.mp lipschitzWith_socFBRoot p 0

/-- Continuity of the residual requires no regularity hypothesis at either input. -/
theorem fb_continuous_fin_zero :
    Continuous (fun p : S × S => socFischerBurmeister p.1 p.2) :=
  continuous_socFBRoot.sub (continuous_fst.add continuous_snd)

/-- The scalar root on the first axis is absolute value, not differentiable at zero. -/
theorem fbRoot_not_differentiableAt_origin :
    ¬ DifferentiableAt ℝ (fun p : S × S => socFBRoot p.1 p.2) 0 := by
  intro h
  let line := fun t : ℝ => (t • socUnit Ray, (0 : S))
  have hl : DifferentiableAt ℝ line 0 :=
    (differentiableAt_id.smul_const _).prodMk (differentiableAt_const _)
  have h' : DifferentiableAt ℝ (fun p : S × S => socFBRoot p.1 p.2) (line 0) := by
    rwa [show line 0 = 0 by simp [line]]
  have ha : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    refine ((WithLp.fstL 2 ℝ ℝ Ray).differentiableAt.comp 0 (h'.comp 0 hl)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    have ht : t • socUnit Ray = WithLp.toLp 2 (t, 0) := by
      apply WithLp.ofLp_injective
      simp [socUnit]
    change |t| = (socFBRoot (t • socUnit Ray) (WithLp.toLp 2 (0, 0))).fst
    rw [ht, fbRoot_fin_zero]
    simp [Real.sqrt_sq_eq_abs]
  have hr : HasDerivWithinAt (abs : ℝ → ℝ) 1 (Set.Ici 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).hasDerivWithinAt.congr (fun _ ht => abs_of_nonneg ht) abs_zero
  have hl' : HasDerivWithinAt (abs : ℝ → ℝ) (-1) (Set.Iic 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).neg.hasDerivWithinAt.congr (fun _ ht => abs_of_nonpos ht)
      (abs_of_nonpos le_rfl)
  have h₁ := (ha.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hr.derivWithin (uniqueDiffWithinAt_Ici 0))
  have h₂ := (ha.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hl'.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith

theorem fb_not_differentiableAt_origin :
    ¬ DifferentiableAt ℝ (fun p : S × S => socFischerBurmeister p.1 p.2) 0 := by
  intro h
  apply fbRoot_not_differentiableAt_origin
  simpa only [socFischerBurmeister_eq, sub_add_cancel] using
    h.fun_add (differentiableAt_fst.fun_add differentiableAt_snd)

end MeritRoot

end Optimlib.Examples

#print axioms Optimlib.lipschitzWith_socFBRoot
#print axioms Optimlib.socFBRoot_sub_isBigO
#print axioms Optimlib.continuous_socFBRoot
#print axioms Optimlib.Examples.fbRoot_boundary_displacement
#print axioms Optimlib.Examples.fbRoot_fin_zero
#print axioms Optimlib.Examples.fbRoot_origin_lipschitz
#print axioms Optimlib.Examples.fb_continuous_fin_zero
#print axioms Optimlib.Examples.fbRoot_not_differentiableAt_origin
#print axioms Optimlib.Examples.fb_not_differentiableAt_origin
