/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Robust

/-!
# Largest balls in an intersection of half-spaces

Minimizing the negative radius gives an LP for finitely many rows in finite dimension.
The equivalence itself needs neither finiteness assumption. A bounded nonempty intersection
in a nontrivial finite-dimensional space admits a largest ball, possibly of radius zero.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The row normals need not have unit norm or even be nonzero. -/
def halfspaceIntersection (a : I → H) (b : I → ℝ) : Set H :=
  {x | ∀ i, ⟪a i, x⟫ ≤ b i}

/-- Feasible center-radius pairs, excluding negative radii even when `S` is empty. -/
def inscribedBallFeasible (S : Set H) : Set (H × ℝ) :=
  {p | 0 ≤ p.2 ∧ Metric.closedBall p.1 p.2 ⊆ S}

/-- Linear inequalities in the center and radius. -/
def chebyshevLinearFeasible (a : I → H) (b : I → ℝ) : Set (H × ℝ) :=
  {p | 0 ≤ p.2 ∧ ∀ i, ⟪a i, p.1⟫ + p.2 * ‖a i‖ ≤ b i}

variable (a : I → H) (b : I → ℝ)

theorem mem_inscribedBallFeasible_halfspaceIntersection_iff (c : H) (r : ℝ) :
    (c, r) ∈ inscribedBallFeasible (halfspaceIntersection a b) ↔
      0 ≤ r ∧ ∀ i, ⟪a i, c⟫ + r * ‖a i‖ ≤ b i := by
  refine and_congr_right fun hr => ?_
  have row (i : I) : (∀ y ∈ Metric.closedBall c r, ⟪a i, y⟫ ≤ b i) ↔
      ⟪a i, c⟫ + r * ‖a i‖ ≤ b i := by
    simpa only [real_inner_comm (a i)] using robustClosedBall_iff c (a i) (b i) hr
  exact ⟨fun h i => (row i).mp fun _ hy => h hy i,
    fun h _ hy i => (row i).mpr (h i) _ hy⟩

theorem inscribedBallFeasible_halfspaceIntersection :
    inscribedBallFeasible (halfspaceIntersection a b) = chebyshevLinearFeasible a b :=
  Set.ext fun p => mem_inscribedBallFeasible_halfspaceIntersection_iff a b p.1 p.2

theorem chebyshevCenter_optimalValue :
    optimalValue (fun p => -p.2) (inscribedBallFeasible (halfspaceIntersection a b)) =
      optimalValue (fun p => -p.2) (chebyshevLinearFeasible a b) := by
  rw [inscribedBallFeasible_halfspaceIntersection]

theorem chebyshevCenter_minimizers :
    minimizers (fun p => -p.2) (inscribedBallFeasible (halfspaceIntersection a b)) =
      minimizers (fun p => -p.2) (chebyshevLinearFeasible a b) := by
  rw [inscribedBallFeasible_halfspaceIntersection]

variable [Nontrivial H] [FiniteDimensional ℝ H]

/-- The center lies in the intersection, and two antipodal points bound twice the radius
by its diameter. Nontriviality is needed for the diameter formula. -/
theorem isCompact_inscribedBallFeasible_halfspaceIntersection
    (hb : Bornology.IsBounded (halfspaceIntersection a b)) :
    IsCompact (inscribedBallFeasible (halfspaceIntersection a b)) := by
  let := FiniteDimensional.proper_real H
  apply Metric.isCompact_of_isClosed_isBounded
  · rw [inscribedBallFeasible_halfspaceIntersection, chebyshevLinearFeasible,
      Set.ofPred_and, Set.ofPred_forall]
    refine (isClosed_le continuous_const continuous_snd).inter (isClosed_iInter fun i => ?_)
    exact isClosed_le ((continuous_const.inner continuous_fst).add
      (continuous_snd.mul continuous_const)) continuous_const
  · apply (hb.prod (Metric.isBounded_Icc 0 (Metric.diam (halfspaceIntersection a b) / 2))).subset
    rintro ⟨c, r⟩ ⟨hr, hsub⟩
    refine ⟨hsub (Metric.mem_closedBall_self hr), hr, ?_⟩
    have hdiam := Metric.diam_mono hsub hb
    rw [Metric.diam_closedBall_eq c hr] at hdiam
    exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr hdiam

/-- A largest inscribed ball exists without strict feasibility or uniqueness of the center. -/
theorem exists_chebyshevCenter (hne : (halfspaceIntersection a b).Nonempty)
    (hb : Bornology.IsBounded (halfspaceIntersection a b)) :
    (minimizers (fun p => -p.2) (inscribedBallFeasible (halfspaceIntersection a b))).Nonempty := by
  apply minimizers_nonempty_of_isCompact
    (isCompact_inscribedBallFeasible_halfspaceIntersection a b hb) _ continuous_snd.neg.continuousOn
  obtain ⟨c, hc⟩ := hne
  exact ⟨(c, 0), le_rfl, by simpa only [Metric.closedBall_zero, Set.singleton_subset_iff] using hc⟩

end Optimlib
