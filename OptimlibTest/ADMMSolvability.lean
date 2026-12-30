import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.ADMMSolvability

private noncomputable def zeroMaps (f : ℝ → EReal) (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) : ADMMProblem ℝ ℝ ℝ where
  f := f
  g := f
  A := 0
  B := 0
  b := 0
  ρ := 1
  ρ_pos := zero_lt_one
  proper_f := hf
  proper_g := hf
  convex_f := hc
  convex_g := hc
  closed_f := hl
  closed_g := hl

private theorem square_strong : IsStronglyConvex (fun x : ℝ => ↑(x ^ 2 : ℝ)) 2 := by
  rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  norm_num [Real.norm_eq_abs, sq_abs]
  exact convexOn_const _ convex_univ

noncomputable def quadratic : ADMMProblem ℝ ℝ ℝ :=
  zeroMaps (fun x => ↑(x ^ 2 : ℝ)) (isProperFunction_coe _)
    (square_strong.convex_realEpigraph (isProperFunction_coe _) (by norm_num))
    (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous

theorem quadratic_solvable : quadratic.Solvable :=
  quadratic.solvable_of_isStronglyConvex square_strong square_strong (by norm_num) (by norm_num)

theorem quadratic_unique_step (s : ADMMState ℝ ℝ ℝ) : ∃! t, quadratic.Step s t :=
  quadratic.existsUnique_step_of_isStronglyConvex square_strong square_strong
    (by norm_num) (by norm_num) s

noncomputable def interval : ADMMProblem ℝ ℝ ℝ :=
  zeroMaps (convexIndicator (Icc 0 1)) (isProperFunction_convexIndicator_iff.mpr
    (nonempty_Icc.mpr zero_le_one)) (convex_realEpigraph_convexIndicator (convex_Icc _ _)) (by
      rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
      exact isClosed_Icc.prod isClosed_Ici)

theorem interval_recession (d : ℝ) (hd : d ≠ 0) : recessionFunction interval.f d = ⊤ := by
  obtain ⟨x, hx, hxd⟩ : ∃ x ∈ Icc (0 : ℝ) 1, x + d ∉ Icc (0 : ℝ) 1 := by
    rcases hd.lt_or_gt with h | h
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, fun hx => h.not_ge (by simpa using hx.1)⟩
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, fun hx => (lt_add_of_pos_right 1 h).not_ge hx.2⟩
  change recessionFunction (convexIndicator (Icc (0 : ℝ) 1)) d = ⊤
  have hm : x ∈ effectiveDomain (convexIndicator (Icc 0 1)) := by simpa using hx
  exact top_unique (le_iSup₂_of_le x hm (by simp [hx, hxd]))

private theorem interval_pos (d : ℝ) (hd : d ≠ 0) (_ : interval.A d = 0) :
    0 < recessionFunction interval.f d := by
  rw [interval_recession d hd]
  exact EReal.zero_lt_top

theorem interval_solvable : interval.Solvable :=
  interval.solvable_of_recessionFunction_pos interval_pos interval_pos

theorem interval_exists_orbit (s : ADMMState ℝ ℝ ℝ) : ∃ u, u 0 = s ∧ interval.IsOrbit u :=
  interval.exists_orbit_of_recessionFunction_pos interval_pos interval_pos s

theorem interval_two_steps (s : ADMMState ℝ ℝ ℝ) :
    interval.Step s ⟨0, 0, s.y⟩ ∧ interval.Step s ⟨1, 1, s.y⟩ ∧ ¬ ∃! t, interval.Step s t := by
  have step (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : interval.Step s ⟨x, x, s.y⟩ := by
    have hm : IsMinOn (convexIndicator (Icc (0 : ℝ) 1)) univ x := by
      refine isMinOn_univ_iff.mpr fun z => ?_
      by_cases hz : z ∈ Icc (0 : ℝ) 1 <;> simp [hx, hz]
    constructor
    · simpa [isMinOn_univ_iff, interval, zeroMaps, admmBlockObjective] using hm
    · simpa [isMinOn_univ_iff, interval, zeroMaps, admmBlockObjective] using hm
    · simp [interval, zeroMaps, ADMMProblem.residual]
  have h₀ := step 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := step 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨h₀, h₁, fun h => zero_ne_one (congrArg ADMMState.x (h.unique h₀ h₁))⟩

end Optimlib.Examples.ADMMSolvability

#print axioms Optimlib.effectiveDomain_admmBlockObjective
#print axioms Optimlib.isProperFunction_admmBlockObjective
#print axioms Optimlib.lowerSemicontinuous_admmBlockObjective
#print axioms Optimlib.convex_realEpigraph_admmBlockObjective
#print axioms Optimlib.recessionFunction_admmBlockObjective_of_map_eq_zero
#print axioms Optimlib.admmBlock_minimizer_eq_of_injective
#print axioms Optimlib.isStronglyConvex_admmBlockObjective
#print axioms Optimlib.recessionFunction_admmBlockObjective_of_map_ne_zero
#print axioms Optimlib.exists_isMinOn_admmBlockObjective_of_recessionFunction_pos
#print axioms Optimlib.existsUnique_isMinOn_admmBlockObjective_of_injective
#print axioms Optimlib.existsUnique_isMinOn_admmBlockObjective_of_isStronglyConvex
#print axioms Optimlib.ADMMProblem.solvable_of_recessionFunction_pos
#print axioms Optimlib.ADMMProblem.exists_orbit_of_recessionFunction_pos
#print axioms Optimlib.ADMMProblem.existsUnique_step_of_injective
#print axioms Optimlib.ADMMProblem.solvable_of_injective
#print axioms Optimlib.ADMMProblem.existsUnique_step_of_isStronglyConvex
#print axioms Optimlib.ADMMProblem.solvable_of_isStronglyConvex
#print axioms Optimlib.Examples.ADMMSolvability.quadratic
#print axioms Optimlib.Examples.ADMMSolvability.quadratic_solvable
#print axioms Optimlib.Examples.ADMMSolvability.quadratic_unique_step
#print axioms Optimlib.Examples.ADMMSolvability.interval
#print axioms Optimlib.Examples.ADMMSolvability.interval_recession
#print axioms Optimlib.Examples.ADMMSolvability.interval_solvable
#print axioms Optimlib.Examples.ADMMSolvability.interval_exists_orbit
#print axioms Optimlib.Examples.ADMMSolvability.interval_two_steps
