/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.CyclicMonotone
public import Optimlib.Variational.MaximalMonotone

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : H → Set H}

def IsMaximalCyclicallyMonotoneGraph (A : H → Set H) : Prop :=
  IsCyclicallyMonotoneGraph A ∧
    ∀ ⦃B : H → Set H⦄, IsCyclicallyMonotoneGraph B → A ≤ B → B ≤ A

theorem IsMaximalCyclicallyMonotoneGraph.exists_eq_convexSubdiff
    (hA : IsMaximalCyclicallyMonotoneGraph A) :
    ∃ f : H → EReal, IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧
      IsClosed (realEpigraph f) ∧ A = convexSubdiff f := by
  obtain ⟨f, hf, hc, hs, h⟩ := isCyclicallyMonotoneGraph_iff_exists_subset_convexSubdiff.mp hA.1
  exact ⟨f, hf, hc, hs, le_antisymm h (hA.2 (isCyclicallyMonotoneGraph_convexSubdiff f) h)⟩

variable [FiniteDimensional ℝ H]

theorem isMaximalCyclicallyMonotoneGraph_convexSubdiff {f : H → EReal}
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hs : IsClosed (realEpigraph f)) :
    IsMaximalCyclicallyMonotoneGraph (convexSubdiff f) := by
  have hm := isMaximalMonotoneGraph_convexSubdiff hf hc
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr hs)
  exact ⟨isCyclicallyMonotoneGraph_convexSubdiff f,
    fun {_} hB h => hm.2 hB.isMonotoneGraph h⟩

theorem isMaximalCyclicallyMonotoneGraph_iff_eq_convexSubdiff :
    IsMaximalCyclicallyMonotoneGraph A ↔ ∃ f : H → EReal, IsProperFunction f ∧
      Convex ℝ (realEpigraph f) ∧ IsClosed (realEpigraph f) ∧ A = convexSubdiff f := by
  refine ⟨IsMaximalCyclicallyMonotoneGraph.exists_eq_convexSubdiff, ?_⟩
  rintro ⟨f, hf, hc, hs, rfl⟩
  exact isMaximalCyclicallyMonotoneGraph_convexSubdiff hf hc hs

end Optimlib
