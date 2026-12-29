/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

private theorem interval_halfspaces (l u : ℝ) :
    Set.Icc l u = halfspaceIntersection ![-1, 1] ![-l, u] := by
  ext c
  simp [halfspaceIntersection, Fin.forall_fin_two]

private theorem interval_rows (l u c r : ℝ) :
    (c, r) ∈ chebyshevLinearFeasible ![-1, 1] ![-l, u] ↔
      0 ≤ r ∧ -c + r ≤ -l ∧ c + r ≤ u := by
  simp [chebyshevLinearFeasible, Fin.forall_fin_two]

/-- Adding the two row bounds gives `2r ≤ 4`. Equality forces the center to be 1. -/
theorem chebyshevCenter_interval :
    let F := inscribedBallFeasible (Set.Icc (-1 : ℝ) 3)
    minimizers (fun p => -p.2) F = {(1, 2)} ∧
      optimalValue (fun p => -p.2) F = ((-2 : ℝ) : EReal) := by
  dsimp only
  rw [interval_halfspaces, chebyshevCenter_minimizers, chebyshevCenter_optimalValue]
  have h : ((1, 2) : ℝ × ℝ) ∈ minimizers (fun p => -p.2)
      (chebyshevLinearFeasible ![-1, 1] ![-(-1), 3]) := by
    constructor
    · rw [interval_rows]
      norm_num
    · rintro ⟨c, r⟩ hp
      obtain ⟨_, hl, hu⟩ := (interval_rows _ _ _ _).mp hp
      change -(2 : ℝ) ≤ -r
      linarith [add_le_add hl hu]
  refine ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨h, ?_⟩, (mem_minimizers_iff_optimalValue.mp h).2⟩
  rintro ⟨c, r⟩ hp
  have hr := eq_of_mem_minimizers hp h
  change -r = -(2 : ℝ) at hr
  obtain ⟨_, hl, hu⟩ := (interval_rows _ _ _ _).mp hp.1
  exact Prod.ext (show c = 1 by linarith) (show r = 2 by linarith)

/-- A zero row is either redundant or inconsistent, independent of the center. -/
theorem chebyshevCenter_zeroNormal (b c r : ℝ) :
    (c, r) ∈ inscribedBallFeasible (halfspaceIntersection (fun _ : Unit => (0 : ℝ)) (fun _ => b)) ↔
      0 ≤ r ∧ 0 ≤ b := by
  rw [mem_inscribedBallFeasible_halfspaceIntersection_iff]
  simp

/-- The constraints `c ≥ 1` and `c ≤ 0` exclude even radius zero. -/
theorem chebyshevCenter_inconsistent :
    let F := inscribedBallFeasible (halfspaceIntersection ![-(1 : ℝ), 1] ![-1, 0])
    F = ∅ ∧ optimalValue (fun p => -p.2) F = ⊤ := by
  have h : inscribedBallFeasible (halfspaceIntersection ![-(1 : ℝ), 1] ![-1, 0]) = ∅ := by
    rw [inscribedBallFeasible_halfspaceIntersection, Set.eq_empty_iff_forall_notMem]
    rintro ⟨c, r⟩ hp
    obtain ⟨hr, hl, hu⟩ := (interval_rows _ _ _ _).mp hp
    linarith
  exact ⟨h, by rw [h, optimalValue_empty]⟩

/-- The existence theorem applies to a singleton, with no positive-radius ball. -/
theorem chebyshevCenter_singleton :
    minimizers (fun p => -p.2) (inscribedBallFeasible ({0} : Set ℝ)) = {(0, 0)} := by
  rw [← Set.Icc_self, interval_halfspaces]
  obtain ⟨p, hp⟩ := exists_chebyshevCenter ![-(1 : ℝ), 1] ![-0, 0]
    (by rw [← interval_halfspaces]; exact Set.nonempty_Icc.mpr le_rfl)
    (by rw [← interval_halfspaces]; exact Metric.isBounded_Icc _ _)
  have unique : ∀ q ∈ minimizers (fun q => -q.2)
      (inscribedBallFeasible (halfspaceIntersection ![-(1 : ℝ), 1] ![-0, 0])), q = (0, 0) := by
    rw [chebyshevCenter_minimizers]
    rintro ⟨c, r⟩ hq
    obtain ⟨hr, hl, hu⟩ := (interval_rows _ _ _ _).mp hq.1
    exact Prod.ext (show c = 0 by linarith) (show r = 0 by linarith)
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨unique p hp ▸ hp, unique⟩

/-- In the whole space every nonnegative radius is feasible. -/
theorem chebyshevCenter_univ (H : Type*) [NormedAddCommGroup H] :
    let F := inscribedBallFeasible (Set.univ : Set H)
    optimalValue (fun p => -p.2) F = ⊥ ∧ minimizers (fun p => -p.2) F = ∅ := by
  intro F
  have h : optimalValue (fun p => -p.2) F = ⊥ := by
    refine (EReal.eq_bot_iff_forall_lt _).mpr fun y => ?_
    have hp : ((0 : H), |y| + 1) ∈ F := ⟨by positivity, Set.subset_univ _⟩
    refine (optimalValue_le _ hp).trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
    change -(|y| + 1) < y
    linarith [neg_le_abs y]
  refine ⟨h, Set.eq_empty_iff_forall_notMem.mpr fun p hp => ?_⟩
  exact EReal.bot_ne_coe _ (h.symm.trans (mem_minimizers_iff_optimalValue.mp hp).2)

local notation "Point" => EuclideanSpace ℝ (Fin 0)

/-- Without nontriviality even a nonempty bounded intersection can have no largest ball. -/
theorem chebyshevCenter_zeroDimension :
    let S := halfspaceIntersection (fun _ : Unit => (0 : Point)) (fun _ => 0)
    S.Nonempty ∧ Bornology.IsBounded S ∧ (∀ c : Point, ∀ r : ℝ, 0 ≤ r → Metric.closedBall c r = S) ∧
      minimizers (fun p => -p.2) (inscribedBallFeasible S) = ∅ := by
  intro S
  have h : S = Set.univ := by ext; simp [S, halfspaceIntersection]
  rw [h]
  refine ⟨Set.univ_nonempty, Set.finite_univ.isBounded, ?_, (chebyshevCenter_univ Point).2⟩
  intro c r hr
  exact Set.eq_univ_of_forall fun x => Subsingleton.elim c x ▸ Metric.mem_closedBall_self hr

end Optimlib.Examples

#print axioms Optimlib.halfspaceIntersection
#print axioms Optimlib.inscribedBallFeasible
#print axioms Optimlib.chebyshevLinearFeasible
#print axioms Optimlib.mem_inscribedBallFeasible_halfspaceIntersection_iff
#print axioms Optimlib.inscribedBallFeasible_halfspaceIntersection
#print axioms Optimlib.chebyshevCenter_optimalValue
#print axioms Optimlib.chebyshevCenter_minimizers
#print axioms Optimlib.isCompact_inscribedBallFeasible_halfspaceIntersection
#print axioms Optimlib.exists_chebyshevCenter
#print axioms Optimlib.Examples.chebyshevCenter_interval
#print axioms Optimlib.Examples.chebyshevCenter_zeroNormal
#print axioms Optimlib.Examples.chebyshevCenter_inconsistent
#print axioms Optimlib.Examples.chebyshevCenter_singleton
#print axioms Optimlib.Examples.chebyshevCenter_univ
#print axioms Optimlib.Examples.chebyshevCenter_zeroDimension
