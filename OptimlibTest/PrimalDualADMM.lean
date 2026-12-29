import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.PrimalDualADMM

noncomputable def P : LinearizedADMM ℝ ℝ where
  f _ := 0
  g z := ↑|z|
  A := ContinuousLinearMap.id ℝ ℝ
  τ := 1 / 4
  σ := 2
  τ_pos := by norm_num
  σ_pos := by norm_num
  bound := by norm_num
  proper_f := isProperFunction_zero ℝ
  proper_g := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  closed_f := lowerSemicontinuous_const
  closed_g := (continuous_coe_real_ereal.comp
    (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous
  convex_f := convex_realEpigraph_zero ℝ
  convex_g := by
    simpa only [realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

theorem linearized_steps :
    P.Step (1 / 4) 2 (3 / 4) 0 (1 / 2) ∧ P.Step 0 (1 / 2) 0 (-1 / 8) (1 / 4) := by
  rw [P.step_iff, P.step_iff, P.dual_eq, P.dual_eq]
  norm_num [P, prox_zero (by norm_num : (0 : ℝ) < 1 / 4),
    prox_abs (by norm_num : (0 : ℝ) < 1 / 2), softThreshold]

theorem aligned_duals :
    P.dual (1 / 4) 2 = 1 ∧ P.dual 0 (1 / 2) = 1 / 2 ∧ P.dual (-1 / 8) (1 / 4) = 0 := by
  rw [linearized_steps.1.dual_eq, linearized_steps.2.dual_eq, P.dual_eq]
  norm_num [P, prox_abs (by norm_num : (0 : ℝ) < 1 / 2), softThreshold]

theorem two_steps :
    IsPrimalDualStep P.f P.g (fun _ => 0) P.A P.τ P.σ (1 / 4) 1 0 (1 / 2) ∧
    IsPrimalDualStep P.f P.g (fun _ => 0) P.A P.τ P.σ 0 (1 / 2) (-1 / 8) 0 := by
  have hs := linearized_steps
  simpa only [aligned_duals.1, aligned_duals.2.1, aligned_duals.2.2] using
    And.intro hs.1.isPrimalDualStep hs.2.isPrimalDualStep

theorem multiplier_not_dual (q : ℝ) :
    ¬ IsPrimalDualStep P.f P.g (fun _ => 0) P.A P.τ P.σ (1 / 4) 2 0 q := by
  intro hs
  have h := (isPrimalDualStep_zero_iff.mp hs).1
  norm_num [P, prox_zero (by norm_num : (0 : ℝ) < 1 / 4)] at h

end Optimlib.Examples.PrimalDualADMM

#print axioms Optimlib.LinearizedADMM
#print axioms Optimlib.LinearizedADMM.proxMetric
#print axioms Optimlib.LinearizedADMM.proxMetric_inner
#print axioms Optimlib.LinearizedADMM.proxMetric_isPositive
#print axioms Optimlib.LinearizedADMM.zObjective
#print axioms Optimlib.LinearizedADMM.xObjective
#print axioms Optimlib.LinearizedADMM.Step
#print axioms Optimlib.LinearizedADMM.IsOrbit
#print axioms Optimlib.LinearizedADMM.dual
#print axioms Optimlib.LinearizedADMM.dual_eq
#print axioms Optimlib.LinearizedADMM.z_min_iff
#print axioms Optimlib.LinearizedADMM.x_min_iff
#print axioms Optimlib.LinearizedADMM.step_iff
#print axioms Optimlib.LinearizedADMM.Step.dual_eq
#print axioms Optimlib.LinearizedADMM.Step.isPrimalDualStep
#print axioms Optimlib.LinearizedADMM.IsOrbit.isPrimalDualOrbit
#print axioms Optimlib.LinearizedADMM.isPrimalDualOrbit_iff
#print axioms Optimlib.Examples.PrimalDualADMM.P
#print axioms Optimlib.Examples.PrimalDualADMM.linearized_steps
#print axioms Optimlib.Examples.PrimalDualADMM.aligned_duals
#print axioms Optimlib.Examples.PrimalDualADMM.two_steps
#print axioms Optimlib.Examples.PrimalDualADMM.multiplier_not_dual
