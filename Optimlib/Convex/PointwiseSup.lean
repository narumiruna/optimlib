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

theorem realEpigraph_iSup (f : ι → X → EReal) :
    realEpigraph (fun x => ⨆ i, f i x) = ⋂ i, realEpigraph (f i) := by
  ext p
  simp only [mem_realEpigraph, iSup_le_iff, Set.mem_iInter]

variable [AddCommMonoid X] [SMul ℝ X]

theorem convex_realEpigraph_iSup {f : ι → X → EReal}
    (hf : ∀ i, Convex ℝ (realEpigraph (f i))) :
    Convex ℝ (realEpigraph (fun x => ⨆ i, f i x)) := by
  rw [realEpigraph_iSup]
  exact convex_iInter hf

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

theorem convexOn_ciSup_of_bddAbove {ι : Type*} [Nonempty ι] {f : ι → X → ℝ}
    (hc : ∀ i, ConvexOn ℝ Set.univ (f i)) (hb : ∀ x, BddAbove (Set.range fun i => f i x)) :
    ConvexOn ℝ Set.univ (fun x => ⨆ i, f i x) := by
  refine ⟨convex_univ, fun x hx y hy a b ha hb' hab => ciSup_le fun i => ?_⟩
  exact ((hc i).2 hx hy ha hb' hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left (le_ciSup (hb x) i) ha)
      (smul_le_smul_of_nonneg_left (le_ciSup (hb y) i) hb'))

end Optimlib
