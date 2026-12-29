/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.CyclicMonotone
public import Optimlib.Variational.MaximalMonotone

/-!
# Maximal cyclically monotone graphs

Cyclic maximality upgrades Rockafellar's subgraph inclusion to equality. The
converse uses maximal monotonicity of a closed proper convex subdifferential.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H → Set H}

/-- A cyclically monotone graph with no proper cyclically monotone extension.
The graph order is pointwise inclusion. -/
def IsMaximalCyclicallyMonotoneGraph (A : H → Set H) : Prop :=
  IsCyclicallyMonotoneGraph A ∧
    ∀ ⦃B : H → Set H⦄, IsCyclicallyMonotoneGraph B → A ≤ B → B ≤ A

/-- A maximal cyclically monotone graph is the entire subdifferential of a
proper closed convex function, without any dimension assumption. -/
theorem IsMaximalCyclicallyMonotoneGraph.exists_eq_convexSubdiff
    (hA : IsMaximalCyclicallyMonotoneGraph A) :
    ∃ f : H → EReal, IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧
      IsClosed (realEpigraph f) ∧ A = convexSubdiff f := by
  obtain ⟨f, hf, hc, hs, h⟩ := isCyclicallyMonotoneGraph_iff_exists_subset_convexSubdiff.mp hA.1
  exact ⟨f, hf, hc, hs, le_antisymm h (hA.2 (isCyclicallyMonotoneGraph_convexSubdiff f) h)⟩

variable [FiniteDimensional ℝ H]

/-- Every cyclically monotone extension is monotone, so the maximal monotonicity
of a proper closed convex subdifferential rules out any proper extension. -/
theorem isMaximalCyclicallyMonotoneGraph_convexSubdiff {f : H → EReal}
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hs : IsClosed (realEpigraph f)) :
    IsMaximalCyclicallyMonotoneGraph (convexSubdiff f) := by
  have hm := isMaximalMonotoneGraph_convexSubdiff hf hc
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hs)
  exact ⟨isCyclicallyMonotoneGraph_convexSubdiff f,
    fun {_} hB h => hm.2 hB.isMonotoneGraph h⟩

/-- Rockafellar's characterization of subdifferentials by maximal cyclic monotonicity. -/
theorem isMaximalCyclicallyMonotoneGraph_iff_eq_convexSubdiff :
    IsMaximalCyclicallyMonotoneGraph A ↔ ∃ f : H → EReal, IsProperFunction f ∧
      Convex ℝ (realEpigraph f) ∧ IsClosed (realEpigraph f) ∧ A = convexSubdiff f := by
  refine ⟨IsMaximalCyclicallyMonotoneGraph.exists_eq_convexSubdiff, ?_⟩
  rintro ⟨f, hf, hc, hs, rfl⟩
  exact isMaximalCyclicallyMonotoneGraph_convexSubdiff hf hc hs

end Optimlib
