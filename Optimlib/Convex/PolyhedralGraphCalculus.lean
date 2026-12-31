module

public import Optimlib.Convex.PolyhedralGraph
public import Optimlib.Convex.PolyhedralImage

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {S T : Set E}

theorem IsPolyhedralSet.isFiniteUnionOfPolyhedra (hS : IsPolyhedralSet S) :
    IsFiniteUnionOfPolyhedra S :=
  ⟨Unit, inferInstance, fun _ => S, fun _ => hS, (Set.iUnion_const S).symm⟩

namespace IsFiniteUnionOfPolyhedra

theorem preimage (hS : IsFiniteUnionOfPolyhedra S) (L : F →L[ℝ] E) :
    IsFiniteUnionOfPolyhedra (L ⁻¹' S) := by
  obtain ⟨ι, _, C, hC, rfl⟩ := hS
  exact ⟨ι, inferInstance, fun i => L ⁻¹' C i, fun i => (hC i).preimage L, Set.preimage_iUnion⟩

theorem image [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hS : IsFiniteUnionOfPolyhedra S) (L : E →L[ℝ] F) :
    IsFiniteUnionOfPolyhedra (L '' S) := by
  obtain ⟨ι, _, C, hC, rfl⟩ := hS
  exact ⟨ι, inferInstance, fun i => L '' C i, fun i => (hC i).image L, Set.image_iUnion⟩

theorem inter (hS : IsFiniteUnionOfPolyhedra S) (hT : IsFiniteUnionOfPolyhedra T) :
    IsFiniteUnionOfPolyhedra (S ∩ T) := by
  obtain ⟨ι, _, C, hC, rfl⟩ := hS
  obtain ⟨κ, _, D, hD, rfl⟩ := hT
  refine ⟨ι × κ, inferInstance, fun p => C p.1 ∩ D p.2, fun p => (hC p.1).inter (hD p.2), ?_⟩
  rw [Set.iUnion_inter_iUnion, Set.iUnion_prod']

theorem prod {U : Set F} (hS : IsFiniteUnionOfPolyhedra S) (hU : IsFiniteUnionOfPolyhedra U) :
    IsFiniteUnionOfPolyhedra (S ×ˢ U) :=
  (hS.preimage (ContinuousLinearMap.fst ℝ E F)).inter
    (hU.preimage (ContinuousLinearMap.snd ℝ E F))

theorem union (hS : IsFiniteUnionOfPolyhedra S) (hT : IsFiniteUnionOfPolyhedra T) :
    IsFiniteUnionOfPolyhedra (S ∪ T) := by
  obtain ⟨ι, _, C, hC, rfl⟩ := hS
  obtain ⟨κ, _, D, hD, rfl⟩ := hT
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim C D, Sum.rec hC hD,
    (Set.iUnion_sum (s := Sum.elim C D)).symm⟩

variable {ι : Type*} [Finite ι] {C : ι → Set E}

theorem of_iUnion (h : ∀ i, IsPolyhedralSet (C i)) : IsFiniteUnionOfPolyhedra (⋃ i, C i) := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fin (Fintype.card ι), inferInstance, C ∘ e, fun i => h (e i),
    (e.surjective.iUnion_comp C).symm⟩

theorem iUnion (h : ∀ i, IsFiniteUnionOfPolyhedra (C i)) :
    IsFiniteUnionOfPolyhedra (⋃ i, C i) := by
  choose κ hκ D hD he using h
  rw [show (⋃ i, C i) = ⋃ p : Σ i, κ i, D p.1 p.2 by simp only [Set.iUnion_sigma, he]]
  exact of_iUnion fun p => hD p.1 p.2

theorem iInter (h : ∀ i, IsFiniteUnionOfPolyhedra (C i)) :
    IsFiniteUnionOfPolyhedra (⋂ i, C i) := by
  choose κ hκ D hD he using h
  have hs : (⋂ i, C i) = ⋃ j : (i : ι) → κ i, ⋂ i, D i (j i) := by
    ext x
    simp only [he, Set.mem_iInter, Set.mem_iUnion]
    exact Classical.skolem
  rw [hs]
  exact of_iUnion fun j => IsPolyhedralSet.iInter fun i => hD i (j i)

end IsFiniteUnionOfPolyhedra

end Optimlib
