/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.Examples

private theorem admm_square_convex :
    Convex ℝ (realEpigraph (fun x : ℝ => ↑(x ^ 2 : ℝ))) := by
  have hc := (convexOn_univ_norm (E := ℝ)).pow (fun _ _ => norm_nonneg _) 2
  simpa [realEpigraph, Real.norm_eq_abs, sq_abs, -EReal.coe_pow] using hc.convex_epigraph

/-- Scalar consensus: minimize `x² + z²` subject to `x = z`, with penalty two. -/
noncomputable def admmConsensus : ADMMProblem ℝ ℝ ℝ where
  f x := ↑(x ^ 2 : ℝ)
  g z := ↑(z ^ 2 : ℝ)
  A := LinearMap.id
  B := -LinearMap.id
  b := 0
  ρ := 2
  ρ_pos := by norm_num
  proper_f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  proper_g := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  closed_f := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  closed_g := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  convex_f := admm_square_convex
  convex_g := admm_square_convex

theorem admm_consensus_saddle : admmConsensus.IsSaddle ⟨0, 0, 0⟩ := by
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_top _, ?_, fun s _ _ => ?_⟩
  · simp [ADMMProblem.residual, admmConsensus]
  simp [ADMMProblem.value, admmConsensus, -EReal.coe_pow]
  positivity

theorem admm_consensus_step (s : ADMMState ℝ ℝ ℝ) :
    let x := s.z / 2 - s.y / 4
    let z := x / 2 + s.y / 4
    admmConsensus.Step s ⟨x, z, s.y + 2 * (x - z)⟩ := by
  intro x z
  constructor
  · refine isMinOn_univ_iff.mpr fun a => ?_
    simp only [admmConsensus, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
      Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff, x]
    linarith only [sq_nonneg (a - (s.z / 2 - s.y / 4))]
  · refine isMinOn_univ_iff.mpr fun a => ?_
    simp only [admmConsensus, admmBlockObjective, LinearMap.id_apply, LinearMap.neg_apply,
      Real.inner_apply, Real.norm_eq_abs, sq_abs, ← EReal.coe_add, EReal.coe_le_coe_iff, z]
    linarith only [sq_nonneg (a - (x / 2 + s.y / 4))]
  · simp [ADMMProblem.residual, admmConsensus, sub_eq_add_neg]

/-- Residual `-1` changes the unscaled multiplier from `4` to `2`, not `6` or `3`. -/
theorem admm_consensus_update : admmConsensus.Step ⟨0, 2, 4⟩ ⟨0, 1, 2⟩ := by
  convert admm_consensus_step ⟨0, 2, 4⟩ using 1
  norm_num

theorem admm_consensus_convergence :
    ∃ u, u 0 = (⟨0, 2, 4⟩ : ADMMState ℝ ℝ ℝ) ∧ admmConsensus.IsOrbit u ∧
      Tendsto (fun i => (u i).x - (u i).z) atTop (𝓝 0) ∧
      Tendsto (fun i => (u i).x ^ 2 + (u i).z ^ 2) atTop (𝓝 0) ∧
      ∃ i < 8, ‖(u (i + 2)).x - (u (i + 2)).z‖ ≤ 1 := by
  have hs : admmConsensus.Solvable := fun s => ⟨_, admm_consensus_step s⟩
  obtain ⟨u, h₀, hu⟩ := hs.exists_orbit ⟨0, 2, 4⟩
  refine ⟨u, h₀, hu, ?_, ?_, ?_⟩
  · simpa [ADMMProblem.residual, admmConsensus, sub_eq_add_neg] using
      hu.tendsto_residual admm_consensus_saddle
  · simpa [ADMMProblem.value, admmConsensus, -EReal.coe_pow] using
      hu.tendsto_value admm_consensus_saddle
  · have h := hu.exists_residual_le admm_consensus_saddle (by decide : 0 < 8)
      (by norm_num : (0 : ℝ) < 1) (by norm_num [h₀, ADMMProblem.potential, admmConsensus])
    simpa [ADMMProblem.residual, admmConsensus, sub_eq_add_neg] using h

private def expEpigraph : Set (ℝ × ℝ) := {p | Real.exp p.1 ≤ p.2}

private theorem admm_indicator_epi :
    realEpigraph (convexIndicator expEpigraph) = expEpigraph ×ˢ Set.Ici 0 := by
  ext ⟨x, t⟩
  by_cases hx : x ∈ expEpigraph <;>
    simp [mem_realEpigraph, hx, EReal.coe_nonneg, EReal.coe_ne_top]

/-- Minimize `z²` subject to `exp x ≤ w` and `w = 1`. The first block is `(x,w)`. -/
noncomputable def admmEscape : ADMMProblem (ℝ × ℝ) ℝ ℝ where
  f := convexIndicator expEpigraph
  g := admmConsensus.g
  A := LinearMap.snd ℝ ℝ ℝ
  B := 0
  b := 1
  ρ := 2
  ρ_pos := by norm_num
  proper_f := isProperFunction_convexIndicator_iff.mpr ⟨(0, 1), by simp [expEpigraph]⟩
  proper_g := admmConsensus.proper_g
  closed_f := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, admm_indicator_epi]
    exact (isClosed_le (Real.continuous_exp.comp continuous_fst) continuous_snd).prod isClosed_Ici
  closed_g := admmConsensus.closed_g
  convex_f := by
    rw [admm_indicator_epi]
    have hc : Convex ℝ expEpigraph := by simpa [expEpigraph] using convexOn_exp.convex_epigraph
    exact hc.prod (convex_Ici 0)
  convex_g := admmConsensus.convex_g

theorem admm_escape_saddle : admmEscape.IsSaddle ⟨(0, 1), 0, 0⟩ := by
  refine ⟨?_, EReal.coe_ne_top _, ?_, fun s hx _ => ?_⟩
  · simp [admmEscape, expEpigraph]
  · simp [ADMMProblem.residual, admmEscape]
  · have hm : s.x ∈ expEpigraph := by simpa [admmEscape] using hx
    have h₀ : ((0, 1) : ℝ × ℝ) ∈ expEpigraph := by simp [expEpigraph]
    simp [ADMMProblem.value, admmEscape, admmConsensus, h₀, hm, -EReal.coe_pow, sq_nonneg]

/-- With old multiplier two, the first block cost is `w² - 1` on the epigraph.
It approaches `-1` along the graph as `x → -∞`, but every finite cost is larger. -/
theorem admm_escape_no_minimum :
    let F := admmBlockObjective admmEscape.f admmEscape.A (-1) 2 admmEscape.ρ
    (∀ p, ((-1 : ℝ) : EReal) < F p) ∧
      Tendsto (fun x => F (x, Real.exp x)) atBot (𝓝 ((-1 : ℝ) : EReal)) := by
  intro F
  have he (p : ℝ × ℝ) (hp : p ∈ expEpigraph) : F p = ↑(p.2 ^ 2 - 1 : ℝ) := by
    simp only [F, admmBlockObjective, admmEscape, convexIndicator_of_mem hp, zero_add,
      Real.inner_apply, LinearMap.snd_apply, Real.norm_eq_abs, sq_abs, EReal.coe_eq_coe_iff]
    ring
  constructor
  · intro p
    by_cases hp : p ∈ expEpigraph
    · rw [he p hp, EReal.coe_lt_coe_iff]
      have hpos : 0 < p.2 := lt_of_lt_of_le (Real.exp_pos _) hp
      linarith only [sq_pos_of_pos hpos]
    · simp only [F, admmBlockObjective, admmEscape, convexIndicator_of_notMem hp,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.coe_lt_top]
  · have h (x : ℝ) := he (x, Real.exp x) (by simp [expEpigraph])
    simp only [h, EReal.tendsto_coe]
    simpa using (Real.tendsto_exp_atBot.pow 2).sub_const 1

/-- Even with a saddle point, there need not be a next iterate from this state. -/
theorem admm_escape_no_step : ¬ ∃ t, admmEscape.Step ⟨(0, 1), 0, 2⟩ t := by
  rintro ⟨t, ht⟩
  apply not_le_of_gt (admm_escape_no_minimum.1 t.x)
  apply ge_of_tendsto admm_escape_no_minimum.2
  have h := isMinOn_univ_iff.mp ht.x_min
  rw [show admmEscape.B 0 - admmEscape.b = -1 by simp [admmEscape]] at h
  exact .of_forall fun x => h (x, Real.exp x)

end Optimlib.Examples

#print axioms Optimlib.ADMMProblem
#print axioms Optimlib.ADMMState
#print axioms Optimlib.admmBlockObjective
#print axioms Optimlib.admmBlock_optimality
#print axioms Optimlib.ADMMProblem.residual
#print axioms Optimlib.ADMMProblem.value
#print axioms Optimlib.ADMMProblem.IsSaddle
#print axioms Optimlib.ADMMProblem.Step
#print axioms Optimlib.ADMMProblem.Solvable
#print axioms Optimlib.ADMMProblem.IsOrbit
#print axioms Optimlib.ADMMProblem.Solvable.exists_orbit
#print axioms Optimlib.ADMMProblem.Step.x_optimality
#print axioms Optimlib.ADMMProblem.Step.z_optimality
#print axioms Optimlib.ADMMProblem.lagrangianGap
#print axioms Optimlib.ADMMProblem.Step.gap_nonneg
#print axioms Optimlib.ADMMProblem.Step.gap_le
#print axioms Optimlib.ADMMProblem.Step.inner_residual_nonpos
#print axioms Optimlib.ADMMProblem.potential
#print axioms Optimlib.ADMMProblem.potential_nonneg
#print axioms Optimlib.ADMMProblem.Step.mixed_decrease
#print axioms Optimlib.ADMMProblem.Step.potential_le
#print axioms Optimlib.ADMMProblem.Step.decrease
#print axioms Optimlib.ADMMProblem.IsSaddle.optimal
#print axioms Optimlib.ADMMProblem.IsOrbit.exists_residual_sq_le
#print axioms Optimlib.ADMMProblem.IsOrbit.exists_residual_le
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_residual
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_gap
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_value
#print axioms Optimlib.ADMMProblem.IsOrbit.tendsto_objective
#print axioms Optimlib.Examples.admmConsensus
#print axioms Optimlib.Examples.admm_consensus_saddle
#print axioms Optimlib.Examples.admm_consensus_step
#print axioms Optimlib.Examples.admm_consensus_update
#print axioms Optimlib.Examples.admm_consensus_convergence
#print axioms Optimlib.Examples.admmEscape
#print axioms Optimlib.Examples.admm_escape_saddle
#print axioms Optimlib.Examples.admm_escape_no_minimum
#print axioms Optimlib.Examples.admm_escape_no_step
