/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.CyclicMonotone

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "e₁" => (!₂[1, 0] : Plane)
local notation "e₂" => (!₂[0, 1] : Plane)

/-- Counterclockwise rotation by a right angle. -/
noncomputable def quarterTurn (x : Plane) : Plane := !₂[-x 1, x 0]

/-- The triangular cycle `0, e₁, e₂, 0` has positive gain. -/
theorem quarterTurn_gain :
    cyclicGain 0 (quarterTurn 0) [(e₁, quarterTurn e₁), (e₂, quarterTurn e₂)] 0 = 1 := by
  norm_num [cyclicGain, quarterTurn, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

/-- A monotone graph need not be cyclically monotone. In fact all two-pair
inequalities for this rotation are equalities. -/
theorem quarterTurn_monotone_not_cyclic :
    IsMonotoneGraph (fun x => {quarterTurn x}) ∧
      ¬ IsCyclicallyMonotoneGraph (fun x => {quarterTurn x}) := by
  constructor
  · rintro x y u v (rfl : u = quarterTurn x) (rfl : v = quarterTurn y)
    apply le_of_eq
    simp [quarterTurn, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  · intro h
    have hle := h (Set.mem_singleton_self (quarterTurn 0))
      [(e₁, quarterTurn e₁), (e₂, quarterTurn e₂)] (by simp)
    rw [quarterTurn_gain] at hle
    exact one_pos.not_ge hle

/-- The empty graph embeds in a proper closed convex subdifferential, but it
cannot be maximal: the constant function has a subgradient at zero. -/
theorem empty_cyclic_not_maximal :
    let A := fun _ : ℝ => (∅ : Set ℝ)
    IsCyclicallyMonotoneGraph A ∧ rockafellarPotential A 0 0 = 0 ∧
      (∃ f : ℝ → EReal, IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧
        IsClosed (realEpigraph f) ∧ ∀ x, A x ⊆ convexSubdiff f x) ∧
      ¬ IsMaximalCyclicallyMonotoneGraph A := by
  intro A
  have h := isCyclicallyMonotoneGraph_convexSubdiff (0 : ℝ → EReal)
  have hsub : A ≤ convexSubdiff (0 : ℝ → EReal) := fun _ => Set.empty_subset _
  have ha : IsCyclicallyMonotoneGraph A := h.mono hsub
  refine ⟨ha, rockafellarPotential_empty _,
    isCyclicallyMonotoneGraph_iff_exists_subset_convexSubdiff.mp ha, fun hm => ?_⟩
  have hz : (0 : ℝ) ∈ convexSubdiff (0 : ℝ → EReal) 0 := by simp [mem_convexSubdiff]
  exact hm.2 h hsub 0 hz

/-- A single pair embeds strictly in a cyclic graph. Inclusion alone cannot
identify a graph with a proper closed convex subdifferential. -/
theorem singleton_strict_extension :
    let A := fun x : ℝ => {u : ℝ | x = 0 ∧ u = 0}
    let B := convexSubdiff (0 : ℝ → EReal)
    IsCyclicallyMonotoneGraph A ∧ 0 ∈ A 0 ∧ A ≤ B ∧ 0 ∈ B 1 ∧ 0 ∉ A 1 ∧
      ¬ IsMaximalCyclicallyMonotoneGraph A := by
  intro A B
  have hb := isCyclicallyMonotoneGraph_convexSubdiff (0 : ℝ → EReal)
  have hz (x : ℝ) : 0 ∈ B x := by simp [B, mem_convexSubdiff]
  have hsub : A ≤ B := by
    rintro x u ⟨_, rfl⟩
    exact hz x
  have hn : 0 ∉ A 1 := fun h => one_ne_zero h.1
  exact ⟨hb.mono hsub, ⟨rfl, rfl⟩, hsub, hz 1, hn, fun hm => hn (hm.2 hb hsub 1 (hz 1))⟩

/-- Nonzero base points translate the affine potential, not its slope. -/
theorem affine_potential (a y : ℝ) :
    rockafellarPotential (fun _ : ℝ => {2}) a 2 y = ((2 * (y - a) : ℝ) : EReal) := by
  have h : IsCyclicallyMonotoneGraph (fun _ : ℝ => {2}) := by
    apply (isCyclicallyMonotoneGraph_convexSubdiff (fun x : ℝ => Real.toEReal (2 * x))).mono
    rintro x u (rfl : u = 2)
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun z => ?_⟩
    rw [Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact le_of_eq (by ring)
  rw [← Real.inner_apply]
  exact le_antisymm
    (h.rockafellarPotential_le_inner (Set.mem_singleton_self _) (Set.mem_singleton_self _))
    (inner_le_rockafellarPotential _ _ _ _)

/-- Every slope at zero, and none elsewhere. -/
def vertical (x : ℝ) : Set ℝ := {_u | x = 0}

/-- The normal graph at a singleton is a vertical line. -/
theorem vertical_eq_convexSubdiff : vertical = convexSubdiff (convexIndicator {0}) := by
  ext x u
  rw [mem_convexSubdiff_convexIndicator_iff]
  constructor
  · rintro (rfl : x = 0)
    simp
  · exact fun h => h.1

/-- Cyclic monotonicity allows arbitrarily many slopes at one point. -/
theorem vertical_cyclic : IsCyclicallyMonotoneGraph vertical := by
  rw [vertical_eq_convexSubdiff]
  exact isCyclicallyMonotoneGraph_convexSubdiff _

/-- Unbounded slopes force `⊤` off the graph domain, not a finite real value. -/
theorem vertical_potential : rockafellarPotential vertical 0 0 = convexIndicator {0} := by
  have h0 := vertical_cyclic.rockafellarPotential_self (show (0 : ℝ) ∈ vertical 0 from rfl)
  funext y
  by_cases hy : y = 0
  · subst y
    simp [h0]
  rw [convexIndicator_of_notMem (show y ∉ ({0} : Set ℝ) from hy), EReal.eq_top_iff_forall_lt]
  intro t
  have h := rockafellarPotential_add_inner_le 0 0
    (show (t + 1) / y ∈ vertical 0 from rfl) y
  rw [h0, zero_add, Real.inner_apply, sub_zero, div_mul_cancel₀ _ hy] at h
  exact (EReal.coe_lt_coe_iff.mpr (lt_add_one t)).trans_le h

/-- Both directions of the characterization apply to a genuinely multivalued
graph. Its subdifferential representation also implies maximal monotonicity. -/
theorem vertical_maximal :
    IsMaximalCyclicallyMonotoneGraph vertical ∧ IsMaximalMonotoneGraph vertical := by
  have hm : IsMaximalCyclicallyMonotoneGraph vertical := by
    apply isMaximalCyclicallyMonotoneGraph_iff_eq_convexSubdiff.mpr
    refine ⟨rockafellarPotential vertical 0 0,
      vertical_cyclic.isProperFunction_rockafellarPotential (show (0 : ℝ) ∈ vertical 0 from rfl),
      convex_realEpigraph_rockafellarPotential _ _ _,
      isClosed_realEpigraph_rockafellarPotential _ _ _, ?_⟩
    rw [vertical_potential, vertical_eq_convexSubdiff]
  obtain ⟨f, hf, hc, hs, he⟩ := isMaximalCyclicallyMonotoneGraph_iff_eq_convexSubdiff.mp hm
  rw [he] at hm ⊢
  exact ⟨hm, isMaximalMonotoneGraph_convexSubdiff hf hc
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hs)⟩

end Optimlib.Examples.CyclicMonotone

#print axioms Optimlib.cyclicGain
#print axioms Optimlib.IsCyclicallyMonotoneGraph
#print axioms Optimlib.IsCyclicallyMonotoneGraph.mono
#print axioms Optimlib.IsCyclicallyMonotoneGraph.isMonotoneGraph
#print axioms Optimlib.isCyclicallyMonotoneGraph_convexSubdiff
#print axioms Optimlib.cyclicGain_append
#print axioms Optimlib.rockafellarPotential
#print axioms Optimlib.inner_le_rockafellarPotential
#print axioms Optimlib.rockafellarPotential_empty
#print axioms Optimlib.IsCyclicallyMonotoneGraph.rockafellarPotential_self
#print axioms Optimlib.rockafellarPotential_add_inner_le
#print axioms Optimlib.IsCyclicallyMonotoneGraph.rockafellarPotential_le_inner
#print axioms Optimlib.IsCyclicallyMonotoneGraph.isProperFunction_rockafellarPotential
#print axioms Optimlib.IsCyclicallyMonotoneGraph.subset_convexSubdiff_rockafellarPotential
#print axioms Optimlib.convex_realEpigraph_rockafellarPotential
#print axioms Optimlib.isClosed_realEpigraph_rockafellarPotential
#print axioms Optimlib.isCyclicallyMonotoneGraph_iff_exists_subset_convexSubdiff
#print axioms Optimlib.IsMaximalCyclicallyMonotoneGraph
#print axioms Optimlib.IsMaximalCyclicallyMonotoneGraph.exists_eq_convexSubdiff
#print axioms Optimlib.isMaximalCyclicallyMonotoneGraph_convexSubdiff
#print axioms Optimlib.isMaximalCyclicallyMonotoneGraph_iff_eq_convexSubdiff
#print axioms Optimlib.Examples.CyclicMonotone.quarterTurn
#print axioms Optimlib.Examples.CyclicMonotone.quarterTurn_gain
#print axioms Optimlib.Examples.CyclicMonotone.quarterTurn_monotone_not_cyclic
#print axioms Optimlib.Examples.CyclicMonotone.empty_cyclic_not_maximal
#print axioms Optimlib.Examples.CyclicMonotone.singleton_strict_extension
#print axioms Optimlib.Examples.CyclicMonotone.affine_potential
#print axioms Optimlib.Examples.CyclicMonotone.vertical
#print axioms Optimlib.Examples.CyclicMonotone.vertical_eq_convexSubdiff
#print axioms Optimlib.Examples.CyclicMonotone.vertical_cyclic
#print axioms Optimlib.Examples.CyclicMonotone.vertical_potential
#print axioms Optimlib.Examples.CyclicMonotone.vertical_maximal
