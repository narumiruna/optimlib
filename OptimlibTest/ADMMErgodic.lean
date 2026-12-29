import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.ADMMErgodic

noncomputable def affine : ADMMProblem ℝ ℝ ℝ where
  f x := ↑(-x : ℝ)
  g z := ↑z
  A := LinearMap.id
  B := -LinearMap.id
  b := 0
  ρ := 1
  ρ_pos := one_pos
  proper_f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  proper_g := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  closed_f := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  closed_g := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  convex_f := by
    simpa [realEpigraph, -EReal.coe_neg] using
      (concaveOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).neg.convex_epigraph
  convex_g := by
    simpa [realEpigraph] using (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

theorem affine_saddle : affine.IsSaddle ⟨0, 0, 1⟩ := by
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_top _, ?_, fun s _ _ => ?_⟩
  · simp [ADMMProblem.residual, affine]
  simp [ADMMProblem.value, ADMMProblem.residual, affine, -EReal.coe_neg]
  linarith

noncomputable def affineOrbit : ℕ → ADMMState ℝ ℝ ℝ
  | 0 => ⟨0, 0, 0⟩
  | 1 => ⟨1, 0, 1⟩
  | _ + 2 => ⟨0, 0, 1⟩

theorem affine_orbit : affine.IsOrbit affineOrbit := by
  have step (x y : ℝ) : affine.Step ⟨x, 0, y⟩ ⟨1 - y, 0, 1⟩ := by
    constructor
    · refine isMinOn_univ_iff.mpr fun a => ?_
      simp only [affine, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
        Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [sq_nonneg (a - (1 - y))]
    · refine isMinOn_univ_iff.mpr fun a => ?_
      simp only [affine, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
        Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith only [sq_nonneg a]
    · simp [ADMMProblem.residual, affine]
  rintro (_ | _ | n)
  · simpa [affineOrbit] using step 0 0
  · simpa [affineOrbit] using step 1 1
  · simpa [affineOrbit] using step 0 1

theorem affine_first_average :
    let a := ADMMState.average affineOrbit 1
    let p : ADMMState ℝ ℝ ℝ := ⟨0, 0, 1⟩
    affineOrbit 0 = ⟨0, 0, 0⟩ ∧ a = ⟨1, 0, 1⟩ ∧ affine.value a - affine.value p = -1 ∧
      |affine.value a - affine.value p| = 1 ∧ affine.lagrangianGap p a = 0 := by
  norm_num [ADMMState.average, iterateAverage, affineOrbit, ADMMProblem.lagrangianGap,
    ADMMProblem.value, ADMMProblem.residual, affine, Real.inner_apply]

theorem affine_average_bounds {N : ℕ} (hN : 0 < N) :
    let a := ADMMState.average affineOrbit N
    let p : ADMMState ℝ ℝ ℝ := ⟨0, 0, 1⟩
    (0 ≤ affine.lagrangianGap p a ∧ affine.lagrangianGap p a ≤ 1 / (2 * N)) ∧
      ‖affine.residual a‖ ≤ 2 / N ∧ |affine.value a - affine.value p| ≤ (1 / 2 + 2) / N := by
  have hφ : affine.potential ⟨0, 0, 1⟩ (affineOrbit 0) = 1 := by
    norm_num [ADMMProblem.potential, affineOrbit, affine]
  have hρ : affine.ρ = 1 := rfl
  simpa only [hφ, hρ, one_mul, Real.sqrt_one, Real.norm_eq_abs, abs_one, mul_one] using
    And.intro (affine_orbit.average_gap_le affine_saddle hN)
      (And.intro (affine_orbit.average_residual_le affine_saddle hN)
        (affine_orbit.average_value_abs_le affine_saddle hN))

end Optimlib.Examples.ADMMErgodic

#print axioms Optimlib.ADMMState.average
#print axioms Optimlib.ADMMProblem.IsOrbit.average_mem_and_value_le
#print axioms Optimlib.ADMMProblem.IsOrbit.smul_residual_average
#print axioms Optimlib.ADMMProblem.IsOrbit.average_gap_le
#print axioms Optimlib.ADMMProblem.IsOrbit.average_residual_le
#print axioms Optimlib.ADMMProblem.IsOrbit.average_value_abs_le
#print axioms Optimlib.Examples.ADMMErgodic.affine
#print axioms Optimlib.Examples.ADMMErgodic.affine_saddle
#print axioms Optimlib.Examples.ADMMErgodic.affineOrbit
#print axioms Optimlib.Examples.ADMMErgodic.affine_orbit
#print axioms Optimlib.Examples.ADMMErgodic.affine_first_average
#print axioms Optimlib.Examples.ADMMErgodic.affine_average_bounds
