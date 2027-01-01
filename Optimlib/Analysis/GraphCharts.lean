module

public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ ν : Type*} [Fintype ι]

private theorem exists_injective_coordinates (E : Submodule ℝ (ι → ℝ)) :
    ∃ S : Finset ι, S.card = finrank ℝ E ∧
      ∀ x y : E, (∀ i ∈ S, x.val i = y.val i) → x = y := by
  classical
  let v : ι → Dual ℝ E := fun i => (LinearMap.proj i).comp E.subtype
  obtain ⟨α, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ v
  let := Fintype.ofInjective a ha
  let p : E →ₗ[ℝ] (α → ℝ) := LinearMap.pi (v ∘ a)
  have hp : Function.Injective p := by
    intro x y h
    have he : Set.EqOn (LinearMap.applyₗ x) (LinearMap.applyₗ y)
        (Set.range (v ∘ a)) := by
      rintro _ ⟨i, rfl⟩
      exact congrFun h i
    ext i
    apply LinearMap.eqOn_span he (x := v i)
    rw [hspan]
    exact Submodule.subset_span (Set.mem_range_self i)
  refine ⟨Finset.univ.image a, ?_, fun x y h => hp (funext fun i => h (a i) (by simp))⟩
  rw [Finset.card_image_of_injective _ ha, Finset.card_univ]
  apply le_antisymm (hli.fintype_card_le_finrank.trans_eq Subspace.dual_finrank_eq)
  exact (LinearMap.finrank_le_finrank_of_injective hp).trans_eq (finrank_pi ℝ)

private theorem exists_graph_of_injective [Fintype κ] [Fintype ν] (E : Submodule ℝ (ι → ℝ))
    (e : κ ⊕ ν ≃ ι) (hd : finrank ℝ E = Fintype.card κ)
    (hp : Function.Injective fun x : E => x.val ∘ e ∘ Sum.inl) :
    ∃ M : Matrix ν κ ℝ, E.map (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap = graph M := by
  classical
  let p := (LinearMap.funLeft ℝ ℝ (e ∘ Sum.inl)).comp E.subtype
  let q := (LinearMap.funLeft ℝ ℝ (e ∘ Sum.inr)).comp E.subtype
  have hb : Function.Bijective p := ⟨hp,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hd.trans (finrank_pi ℝ).symm)).mp hp⟩
  let u := LinearEquiv.ofBijective p hb
  let f := q.comp u.symm.toLinearMap
  refine ⟨LinearMap.toMatrix' f, Submodule.eq_of_le_of_finrank_eq ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change q ⟨x, hx⟩ = LinearMap.toMatrix' f *ᵥ u ⟨x, hx⟩
    rw [LinearMap.toMatrix'_mulVec]
    exact (congrArg q (u.symm_apply_apply ⟨x, hx⟩)).symm
  · rw [← ((LinearEquiv.funCongrLeft ℝ ℝ e).submoduleMap E).finrank_eq, finrank_graph, hd]

private theorem IsRational.reindex [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
    (h : IsRational E) (e : κ ≃ ι) :
    let F := E.map (LinearEquiv.funCongrLeft ℝ ℝ e).toLinearMap
    IsRational F ∧ height F = height E := by
  intro F
  let b := finBasis ℤ (integerLattice E)
  let r := LinearEquiv.funCongrLeft ℤ ℤ e
  have hL : (integerLattice E).map r.toLinearMap = integerLattice F := by
    ext z
    rw [Submodule.mem_map_equiv, mem_integerLattice, mem_integerLattice,
      Submodule.mem_map_equiv]
    rfl
  let c := b.map (r.ofSubmodules _ _ hL)
  constructor
  · apply isRational_of_span (fun i => (b i).val ∘ e)
    unfold F
    conv_rhs => rw [← h.span_basis b, Submodule.map_span, ← Set.range_comp]
    rfl
  · have hg : (basisMatrix c)ᵀ * basisMatrix c = (basisMatrix b)ᵀ * basisMatrix b := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact e.sum_comp (fun k => (b i).val k * (b j).val k)
    rw [height_eq c, height_eq b, gramDet, hg, gramDet]

theorem exists_graph_charts (ι : Type*) [Fintype ι] (s : ℕ) :
    ∃ e : {S : Finset ι // S.card = s} → ((Fin s ⊕ Fin (Fintype.card ι - s)) ≃ ι),
    ∀ E : Submodule ℝ (ι → ℝ), finrank ℝ E = s → IsRational E →
      ∃ S : {S : Finset ι // S.card = s}, ∃ M : Matrix (Fin (Fintype.card ι - s)) (Fin s) ℝ,
        IsRational (graph M) ∧ height (graph M) = height E ∧
        ∀ x : ι → ℝ, x ∈ E ↔ (x ∘ e S) ∈ graph M := by
  classical
  let left (S : {S : Finset ι // S.card = s}) : Fin s ≃ S.val :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe S.val).trans S.property)).symm
  let right (S : {S : Finset ι // S.card = s}) :
      Fin (Fintype.card ι - s) ≃ {i // i ∉ S.val} :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl (· ∈ S.val), Fintype.card_coe, S.property])).symm
  let e (S : {S : Finset ι // S.card = s}) :=
    (Equiv.sumCongr (left S) (right S)).trans (Equiv.sumCompl (· ∈ S.val))
  refine ⟨e, ?_⟩
  intro E hd h
  obtain ⟨T, hT, hinj⟩ := exists_injective_coordinates E
  let S : {S : Finset ι // S.card = s} := ⟨T, hT.trans hd⟩
  have hp : Function.Injective fun x : E => x.val ∘ e S ∘ Sum.inl := by
    intro x y hxy
    apply hinj x y
    intro i hi
    obtain ⟨j, hj⟩ := (left S).surjective ⟨i, hi⟩
    have he : e S (Sum.inl j) = i := congrArg Subtype.val hj
    rw [← he]
    exact congrFun hxy j
  obtain ⟨M, hM⟩ := exists_graph_of_injective E (e S) (hd.trans (Fintype.card_fin s).symm) hp
  refine ⟨S, M, ?_⟩
  rw [← hM]
  obtain ⟨hr, hh⟩ := h.reindex (e S)
  refine ⟨hr, hh, fun x => ?_⟩
  change x ∈ E ↔ LinearEquiv.funCongrLeft ℝ ℝ (e S) x ∈ _
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]

end Optimlib.RationalSubspace
