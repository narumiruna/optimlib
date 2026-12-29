/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Optimlib.Convex.Conjugate

public section

set_option autoImplicit false

namespace Optimlib

variable {ι : Sort*} {X : Type*}

/-- The empty intersection gives the whole epigraph space, as the empty supremum is `⊥`. -/
theorem realEpigraph_iSup (f : ι → X → EReal) :
    realEpigraph (fun x => ⨆ i, f i x) = ⋂ i, realEpigraph (f i) := by
  ext p
  simp only [mem_realEpigraph, iSup_le_iff, Set.mem_iInter]

variable [AddCommMonoid X] [SMul ℝ X]

/-- Pointwise suprema preserve convex epigraphs, even at infinite values. -/
theorem convex_realEpigraph_iSup {f : ι → X → EReal}
    (hf : ∀ i, Convex ℝ (realEpigraph (f i))) :
    Convex ℝ (realEpigraph (fun x => ⨆ i, f i x)) := by
  rw [realEpigraph_iSup]
  exact convex_iInter hf

/-- A real representation of the extended supremum is convex on the common domain.
No index needs to attain the supremum, and values outside `S` are unrestricted. -/
theorem convexOn_of_iSup_eq_coe {S : Set X} {f : ι → X → ℝ} {g : X → ℝ}
    (hS : Convex ℝ S) (hf : ∀ i, ConvexOn ℝ S (f i))
    (hg : ∀ x ∈ S, (⨆ i, (f i x : EReal)) = (g x : EReal)) : ConvexOn ℝ S g := by
  apply convexOn_of_convex_epigraph
  have he : {p : X × ℝ | p.1 ∈ S ∧ g p.1 ≤ p.2} =
      (S ×ˢ Set.univ) ∩ ⋂ i, {p : X × ℝ | p.1 ∈ S ∧ f i p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    by_cases hx : x ∈ S
    · simpa [hx, iSup_le_iff] using
        (show (g x : EReal) ≤ t ↔ (⨆ i, (f i x : EReal)) ≤ t by rw [hg x hx])
    · simp [hx]
  rw [he]
  exact (hS.prod convex_univ).inter (convex_iInter fun i => (hf i).convex_epigraph)

end Optimlib
