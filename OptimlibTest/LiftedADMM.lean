import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.LiftedADMM

open LinearizedADMM Filter Topology

noncomputable def model (τ : ℝ) (ht : 0 < τ) (hb : τ * 2 ≤ 1) : LinearizedADMM ℝ ℝ where
  f _ := 0
  g := convexIndicator {0}
  A := ContinuousLinearMap.id ℝ ℝ
  τ := τ
  σ := 2
  τ_pos := ht
  σ_pos := by norm_num
  bound := by simpa using hb
  proper_f := isProperFunction_zero ℝ
  proper_g := isProperFunction_convexIndicator_iff.mpr (Set.singleton_nonempty _)
  closed_f := lowerSemicontinuous_const
  closed_g := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_singleton.prod isClosed_Ici
  convex_f := convex_realEpigraph_zero ℝ
  convex_g := convex_realEpigraph_convexIndicator (convex_singleton _)

noncomputable abbrev P := model (1 / 4) (by norm_num) (by norm_num)
noncomputable abbrev Q := model (1 / 2) (by norm_num) (by norm_num)
noncomputable abbrev D := ContinuousLinearMap.id ℝ ℝ

theorem factors :
    P.IsLiftFactor D ∧ D ≠ 0 ∧ Q.IsLiftFactor 0 ∧ Q.τ * Q.σ * ‖Q.A‖ ^ 2 = 1 := by
  refine ⟨?_, fun he => ?_, ?_, ?_⟩
  · norm_num [IsLiftFactor, P, model, D, two_smul]
  · have h := DFunLike.congr_fun he 1
    norm_num [D] at h
  · norm_num [IsLiftFactor, Q, model]
  · norm_num [Q, model]

private theorem prox_at_zero (a : ℝ) :
    prox (convexIndicator {(0 : ℝ)}) (1 / 2) a = 0 := by
  rw [prox_convexIndicator_eq_iff (Set.singleton_nonempty _) isClosed_singleton
    (convex_singleton _) (by norm_num : (0 : ℝ) < 1 / 2), mem_minimizers_iff, isMinOn_iff]
  simp

theorem nonzero_steps :
    (P.lift D).Step (liftState 1 0 0 2 2) (liftState 0 0 2 2 (-2)) ∧
    (P.lift D).Step (liftState 0 0 2 2 (-2)) (liftState (-1 / 2) 0 (-1) 1 (-1)) := by
  simp only [P.lift_step_iff factors.1, P.step_iff, P.dual_eq]
  norm_num [P, D, model, prox_at_zero, prox_zero (by norm_num : (0 : ℝ) < 1 / 4)]

theorem boundary_steps :
    (Q.lift 0).Step (liftState 1 0 0 2 0) (liftState (-1) 0 0 0 0) ∧
    (Q.lift 0).Step (liftState (-1) 0 0 0 0) (liftState 0 0 0 0 0) := by
  simp only [Q.lift_step_iff factors.2.2.1, Q.step_iff, Q.dual_eq]
  norm_num [Q, model, prox_at_zero, prox_zero (by norm_num : (0 : ℝ) < 1 / 2)]

theorem corrected_step_required :
    P.Step 1 2 0 0 2 ∧ ¬ (P.lift 0).Step (liftState 1 0 0 2 0) (liftState 0 0 0 2 0) := by
  refine ⟨((P.lift_step_iff factors.1 ..).mp nonzero_steps.1).1, fun h => ?_⟩
  have hmin := isMinOn_univ_iff.mp h.z_min (-1)
  norm_num [admmBlockObjective, lift, P, model, liftState, WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_inner_apply, Real.inner_apply] at hmin
  exact not_le_of_gt zero_lt_one hmin

theorem nonzero_dr :
    (P.lift D).dualPoint (liftState 0 0 2 2 (-2)) = WithLp.toLp 2 (2, -2) ∧
    (P.lift D).dualDR (WithLp.toLp 2 (2, -2)) = WithLp.toLp 2 (2, 0) := by
  have he : (P.lift D).dualPoint (liftState 0 0 2 2 (-2)) = WithLp.toLp 2 (2, -2) := by
    rw [P.lift_dualPoint factors.1 nonzero_steps.1, P.dual_eq]
    norm_num [drPoint, P, D, model, prox_at_zero]
  refine ⟨he, ?_⟩
  rw [← he, ← nonzero_steps.2.dualDR nonzero_steps.1, P.lift_dualPoint factors.1 nonzero_steps.2,
    P.dual_eq]
  norm_num [drPoint, P, D, model, prox_at_zero]

noncomputable def boundaryX : ℕ → ℝ := fun | 0 => 1 | 1 => -1 | _ => 0
noncomputable def boundaryU : ℕ → ℝ := fun | 0 => 2 | _ => 0

theorem boundary_orbit :
    (Q.lift 0).IsOrbit (fun n => liftState (boundaryX n) 0 0 (boundaryU n) 0) := by
  rintro (_ | _ | n)
  · exact boundary_steps.1
  · exact boundary_steps.2
  change (Q.lift 0).Step (liftState 0 0 0 0 0) (liftState 0 0 0 0 0)
  rw [Q.lift_step_iff factors.2.2.1, Q.step_iff, Q.dual_eq]
  norm_num [Q, model, prox_at_zero, prox_zero (by norm_num : (0 : ℝ) < 1 / 2)]

theorem boundary_dr (k : ℕ) :
    (Q.lift 0).dualPoint (liftState (-1) 0 0 0 0) = WithLp.toLp 2 (2, 0) ∧
    (Q.lift 0).dualDR^[k + 1] (WithLp.toLp 2 (2, 0)) = 0 := by
  let X := boundaryX
  let U := boundaryU
  have ho := boundary_orbit
  have hp := (Q.isPrimalDualOrbit_iff_lift factors.2.2.1 X (fun n => Q.dual (X n) (U n))
    2 0 0 0).mpr ⟨0, 0, U, 0, rfl, rfl, rfl, rfl, ho, fun _ => rfl⟩
  have h₀ : Q.drPoint 0 (X 0) (Q.dual (X 0) (U 0)) = WithLp.toLp 2 (2, 0) := by
    rw [Q.dual_eq]
    norm_num [X, U, boundaryX, boundaryU, drPoint, Q, model, prox_at_zero]
  rw [Q.lift_dualPoint factors.2.2.1 boundary_steps.1, ← h₀,
    ← Q.drPoint_eq_iterate factors.2.2.1 hp.1 hp.2]
  refine ⟨rfl, ?_⟩
  rw [Q.dual_eq]
  cases k <;> norm_num [X, U, boundaryX, boundaryU, drPoint, Q, model, prox_at_zero]

theorem boundary_injective :
    ¬ Function.Injective (0 : ℝ →L[ℝ] ℝ) ∧ Function.Injective (Q.lift 0).A ∧
      Function.Injective (Q.lift 0).B :=
  ⟨fun h => zero_ne_one (h (a₁ := 0) (a₂ := 1) rfl), Q.lift_A_injective 0,
    factors.2.2.1.lift_B_injective⟩

theorem boundary_convergence :
    IsFenchelSaddle Q.f Q.g (fun _ => 0) Q.A 0 0 ∧
      Tendsto boundaryX atTop (𝓝 0) ∧ Tendsto boundaryU atTop (𝓝 0) ∧
      Tendsto (fun n => Q.dual (boundaryX n) (boundaryU n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (boundaryX n, Q.dual (boundaryX n) (boundaryU n))) atTop (𝓝 (0, 0)) := by
  have hs : IsFenchelSaddle Q.f Q.g (fun _ => 0) Q.A 0 0 := by
    apply (Q.liftState_isSaddle_iff factors.2.2.1 0 0).mp
    rw [map_zero, map_zero, ← ADMMProblem.step_self_iff]
    exact boundary_orbit 2
  have ho := ((Q.lift_orbit_iff factors.2.2.1 boundaryX 0 0 boundaryU 0).mp boundary_orbit).1
  obtain ⟨x, y, hxy, hx, hz, hu, hd⟩ := ho.tendsto hs
  have ex : x = 0 := tendsto_nhds_unique hz tendsto_const_nhds
  have ey : y = 0 := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr hu) tendsto_const_nhds
  subst x y
  obtain ⟨p, q, _, hpq⟩ := Q.tendsto_primalDualOrbit ho.isPrimalDualOrbit (u₀ := 2) rfl hs
  rw [tendsto_nhds_unique hpq (hx.prodMk_nhds hd)] at hpq
  exact ⟨hxy, hx, hu, hd, hpq⟩

theorem initial_mismatch :
    (P.lift D).dualPoint (liftState 0 0 2 2 (-2)) ≠
      (P.lift D).dualDR ((P.lift D).dualPoint (liftState 1 0 0 2 2)) := by
  have hs : (P.lift D).Step (liftState 0 0 0 0 0) (liftState 0 0 0 0 0) := by
    rw [P.lift_step_iff factors.1, P.step_iff, P.dual_eq]
    norm_num [P, D, model, prox_at_zero, prox_zero (by norm_num : (0 : ℝ) < 1 / 4)]
  have he : (P.lift D).dualPoint (liftState 1 0 0 2 2) =
      (P.lift D).dualPoint (liftState 0 0 0 0 0) := by
    change WithLp.toLp 2 ((2 : ℝ) - 2 * 1, (2 : ℝ) - 2 * 1) =
      WithLp.toLp 2 ((0 : ℝ) - 2 * 0, (0 : ℝ) - 2 * 0)
    norm_num
  rw [he, ← hs.dualDR hs, nonzero_dr.1, P.lift_dualPoint factors.1 hs, P.dual_eq]
  norm_num [drPoint, P, D, model, prox_at_zero, (WithLp.toLp_injective 2).eq_iff]

end Optimlib.Examples.LiftedADMM

#print axioms Optimlib.LinearizedADMM.IsLiftFactor
#print axioms Optimlib.LinearizedADMM.isLiftFactor_iff
#print axioms Optimlib.LinearizedADMM.exists_liftFactor
#print axioms Optimlib.LinearizedADMM.IsLiftFactor.inner_eq
#print axioms Optimlib.LinearizedADMM.lift
#print axioms Optimlib.LinearizedADMM.liftState
#print axioms Optimlib.LinearizedADMM.lift_step_iff
#print axioms Optimlib.LinearizedADMM.lift_solvable
#print axioms Optimlib.LinearizedADMM.lift_orbit_iff
#print axioms Optimlib.LinearizedADMM.IsOrbit.exists_lift
#print axioms Optimlib.LinearizedADMM.isPrimalDualOrbit_iff_lift
#print axioms Optimlib.LinearizedADMM.drPoint
#print axioms Optimlib.LinearizedADMM.lift_dualPoint
#print axioms Optimlib.LinearizedADMM.IsOrbit.dualDR
#print axioms Optimlib.LinearizedADMM.IsOrbit.drPoint_eq_iterate
#print axioms Optimlib.LinearizedADMM.drPoint_eq_iterate
#print axioms Optimlib.LinearizedADMM.IsLiftFactor.norm_sq_add_norm_sq
#print axioms Optimlib.LinearizedADMM.lift_A_injective
#print axioms Optimlib.LinearizedADMM.IsLiftFactor.lift_B_injective
#print axioms Optimlib.LinearizedADMM.step_self_iff
#print axioms Optimlib.LinearizedADMM.lift_isSaddle_iff
#print axioms Optimlib.LinearizedADMM.liftState_isSaddle_iff
#print axioms Optimlib.LinearizedADMM.IsOrbit.tendsto
#print axioms Optimlib.LinearizedADMM.tendsto_primalDualOrbit
#print axioms Optimlib.Examples.LiftedADMM.model
#print axioms Optimlib.Examples.LiftedADMM.P
#print axioms Optimlib.Examples.LiftedADMM.Q
#print axioms Optimlib.Examples.LiftedADMM.D
#print axioms Optimlib.Examples.LiftedADMM.factors
#print axioms Optimlib.Examples.LiftedADMM.prox_at_zero
#print axioms Optimlib.Examples.LiftedADMM.nonzero_steps
#print axioms Optimlib.Examples.LiftedADMM.boundary_steps
#print axioms Optimlib.Examples.LiftedADMM.corrected_step_required
#print axioms Optimlib.Examples.LiftedADMM.nonzero_dr
#print axioms Optimlib.Examples.LiftedADMM.boundaryX
#print axioms Optimlib.Examples.LiftedADMM.boundaryU
#print axioms Optimlib.Examples.LiftedADMM.boundary_orbit
#print axioms Optimlib.Examples.LiftedADMM.boundary_dr
#print axioms Optimlib.Examples.LiftedADMM.boundary_injective
#print axioms Optimlib.Examples.LiftedADMM.boundary_convergence
#print axioms Optimlib.Examples.LiftedADMM.initial_mismatch
