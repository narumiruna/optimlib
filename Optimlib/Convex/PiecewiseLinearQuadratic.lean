module

public import Optimlib.Analysis.QuadraticObjective
public import Optimlib.Convex.Epigraph
public import Optimlib.Convex.PolyhedralGraph
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.InnerProductSpace.Continuous
import Optimlib.Analysis.Descent

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

structure PLQPiece (f : H → EReal) where
  cell : Set H
  polyhedral : IsPolyhedralSet cell
  A : H →L[ℝ] H
  b : H
  c : ℝ
  symmetric : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫
  formula : ∀ x ∈ cell, f x = ↑(quadraticObjective A b x + c)

structure IsPiecewiseLinearQuadratic (f : H → EReal) : Prop where
  proper : IsProperFunction f
  convex : Convex ℝ (realEpigraph f)
  pieces : ∃ (ι : Type) (_ : Fintype ι) (P : ι → PLQPiece f),
    effectiveDomain f = ⋃ i, (P i).cell

theorem PLQPiece.subset_effectiveDomain (P : PLQPiece f) : P.cell ⊆ effectiveDomain f := by
  intro x hx
  rw [mem_effectiveDomain, P.formula x hx]
  exact EReal.coe_ne_top _

theorem IsPiecewiseLinearQuadratic.lsc (hf : IsPiecewiseLinearQuadratic f) :
    LowerSemicontinuous f := by
  obtain ⟨ι, _, P, hdom⟩ := hf.pieces
  have he : realEpigraph f = ⋃ i, {p : H × ℝ | p.1 ∈ (P i).cell ∧
      quadraticObjective (P i).A (P i).b p.1 + (P i).c ≤ p.2} := by
    ext ⟨x, t⟩
    rw [mem_iUnion]
    constructor
    · intro h
      have hx : x ∈ effectiveDomain f := mem_effectiveDomain_iff_exists_mem_realEpigraph.mpr ⟨t, h⟩
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hdom ▸ hx)
      refine ⟨i, hi, ?_⟩
      change f x ≤ ↑t at h
      rwa [(P i).formula x hi, EReal.coe_le_coe_iff] at h
    · rintro ⟨i, hi, ht⟩
      change f x ≤ ↑t
      rw [(P i).formula x hi]
      exact EReal.coe_le_coe ht
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
  exact isClosed_iUnion_of_finite fun i =>
    ((P i).polyhedral.isClosed.preimage continuous_fst).inter
      (isClosed_le (by unfold quadraticObjective; fun_prop) continuous_snd)

theorem IsPolyhedralFunction.isPiecewiseLinearQuadratic [CompleteSpace H]
    (hp : IsPolyhedralFunction f) (hf : IsProperFunction f) : IsPiecewiseLinearQuadratic f := by
  obtain ⟨D, _, hD, ι, _, _, a, b, he, hout⟩ := (isPolyhedralFunction_iff_affine_max hf).mp hp
  let C (i : ι) := D ∩ {x | ∀ j, (a j - a i) x ≤ b i - b j}
  have hC (i : ι) : IsPolyhedralSet (C i) :=
    hD.inter (IsPolyhedralSet.of_forall (fun j => a j - a i) (fun j => b i - b j))
  have active (i : ι) (x : H) :
      x ∈ C i ↔ x ∈ D ∧ (⨆ j, a j x + b j) ≤ a i x + b i := by
    rw [ciSup_le_iff (Finite.bddAbove_range _)]
    refine and_congr_right fun _ => forall_congr' fun j => ?_
    change a j x - a i x ≤ b i - b j ↔ _
    constructor <;> intro <;> linarith
  let P (i : ι) : PLQPiece f := {
    cell := C i
    polyhedral := hC i
    A := 0
    b := -(InnerProductSpace.toDual ℝ H).symm (a i)
    c := b i
    symmetric := by simp
    formula := by
      intro x hx
      obtain ⟨hd, hu⟩ := (active i x).mp hx
      rw [he x hd, le_antisymm hu (le_ciSup (Finite.bddAbove_range fun j => a j x + b j) i)]
      simp [quadraticObjective, InnerProductSpace.toDual_symm_apply] }
  refine ⟨hf, IsPolyhedralSet.convex hp, ι, inferInstance, P, Set.Subset.antisymm ?_
    (iUnion_subset fun i => (P i).subset_effectiveDomain)⟩
  intro x hx
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => a i x + b i)
  exact mem_iUnion.mpr ⟨i, (active i x).mpr ⟨by_contra fun h => hx (hout x h), hi.ge⟩⟩

private theorem PLQPiece.tilt_min_iff [CompleteSpace H] (P : PLQPiece f) {x u : H}
    (hx : x ∈ P.cell)
    (hc : ConvexOn ℝ (effectiveDomain f) (fun y => (f y).toReal - ⟪u, y⟫)) :
    IsMinOn (fun y => (f y).toReal - ⟪u, y⟫) P.cell x ↔
      u - (P.A x - P.b) ∈ convexSubdiff (convexIndicator P.cell) x := by
  let q (y : H) := quadraticObjective P.A (P.b + u) y + P.c
  have he (y : H) (hy : y ∈ P.cell) : (f y).toReal - ⟪u, y⟫ = q y := by
    rw [P.formula y hy, EReal.toReal_coe]
    unfold q quadraticObjective
    rw [inner_add_left]
    ring
  have hq : ConvexOn ℝ P.cell q :=
    (hc.subset P.subset_effectiveDomain P.polyhedral.convex).congr fun y hy => he y hy
  have hd := (hasGradientAt_quadraticObjective P.symmetric (P.b + u) x).hasFDerivAt.add_const P.c
  have hm : IsMinOn (fun y => (f y).toReal - ⟪u, y⟫) P.cell x ↔ IsMinOn q P.cell x := by
    rw [isMinOn_iff, isMinOn_iff]
    refine forall_congr' fun y => forall_congr' fun hy => ?_
    rw [he x hx, he y hy]
  rw [hm, mem_convexSubdiff_convexIndicator_iff, and_iff_right hx,
    show u - (P.A x - P.b) = -(P.A x - (P.b + u)) by abel]
  simp only [inner_neg_left, neg_nonpos]
  constructor
  · intro h y hy
    exact h.isLocalMinOn.hasFDerivWithinAt_nonneg hd.hasFDerivWithinAt
      (sub_mem_posTangentConeAt_of_segment_subset (hq.1.segment_subset hx hy))
  · exact fun h _ hy => (le_add_of_nonneg_right (h _ hy)).trans
      (add_fderiv_le_of_convexOn hq hx hy hd)

theorem mem_convexSubdiff_iff_of_plq_cover [CompleteSpace H] (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) {ι : Type*} [Finite ι] (P : ι → PLQPiece f)
    (hdom : effectiveDomain f = ⋃ i, (P i).cell) {x u : H} :
    u ∈ convexSubdiff f x ↔ x ∈ effectiveDomain f ∧ ∀ i, x ∈ (P i).cell →
      u - ((P i).A x - (P i).b) ∈ convexSubdiff (convexIndicator (P i).cell) x := by
  have hfc := (convex_realEpigraph_iff_on_domain hf).mp hc
  let g (y : H) := (f y).toReal - ⟪u, y⟫
  have hg : ConvexOn ℝ (effectiveDomain f) g :=
    hfc.sub ((innerSL ℝ u).toLinearMap.concaveOn hfc.1)
  have hm (hx : x ∈ effectiveDomain f) : u ∈ convexSubdiff f x ↔ IsMinOn g (effectiveDomain f) x := by
    rw [mem_convexSubdiff_iff_on_domain hf hx, isMinOn_iff]
    refine forall_congr' fun y => forall_congr' fun _ => ?_
    unfold g
    rw [inner_sub_right]
    constructor <;> intro <;> linarith
  constructor
  · intro h
    exact ⟨h.1, fun i hi => ((P i).tilt_min_iff hi hg).mp
      (((hm h.1).mp h).of_subset (P i).subset_effectiveDomain)⟩
  · rintro ⟨hx, h⟩
    refine (hm hx).mpr (IsMinOn.of_isLocalMinOn_of_convexOn hx ?_ hg)
    have hnear : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ (P i).cell → x ∈ (P i).cell := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : x ∈ (P i).cell
      · exact Eventually.of_forall fun _ _ => hi
      · filter_upwards [(P i).polyhedral.isClosed.isOpen_compl.mem_nhds hi] with y hy
        exact fun hy' => (hy hy').elim
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hn hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hdom ▸ hy)
    exact isMinOn_iff.mp (((P i).tilt_min_iff (hn i hi) hg).mpr (h i (hn i hi))) y hi

private theorem finiteUnion_of_closed_incidence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set E} (hS : IsClosed S) {ι : Type} [Fintype ι]
    (D T : ι → Set E) (hD : ∀ i, IsPolyhedralSet (D i)) (hT : ∀ i, IsFiniteUnionOfPolyhedra (T i))
    (hmem : ∀ x, x ∈ S ↔ (∃ i, x ∈ D i) ∧ ∀ i, x ∈ D i → x ∈ T i) :
    IsFiniteUnionOfPolyhedra S := by
  classical
  choose κ hκ a b hd using fun i => hD i
  choose τ hτ B hB ht using hT
  let U (i : ι) : κ i ⊕ τ i → Set E := Sum.elim (fun j => {x | b i j < a i j x}) (B i)
  let V (i : ι) : κ i ⊕ τ i → Set E := Sum.elim (fun j => {x | b i j ≤ a i j x}) (B i)
  have hu (x : E) (i : ι) : (x ∈ D i → x ∈ T i) ↔ ∃ j, x ∈ U i j := by
    rw [hd, ht, mem_ofPred_eq, mem_iUnion]
    simp [U, Sum.exists, imp_iff_not_or]
  have hv (i : ι) (j : κ i ⊕ τ i) : IsPolyhedralSet (V i j) := by
    cases j with
    | inl j =>
      convert IsPolyhedralSet.halfSpace (-(a i j)) (-(b i j)) using 1
      ext x
      exact (neg_le_neg_iff).symm
    | inr j => exact hB i j
  have huv (i : ι) (j : κ i ⊕ τ i) : U i j ⊆ V i j := by
    cases j with
    | inl j => exact fun x h => (show b i j < a i j x from h).le
    | inr j => exact Subset.rfl
  have hseg (i : ι) (j : κ i ⊕ τ i) (x y : E) (hx : x ∈ U i j) (hy : y ∈ V i j) :
      openSegment ℝ x y ⊆ U i j := by
    cases j with
    | inl j =>
      rintro _ ⟨s, t, hs, ht, hst, rfl⟩
      change b i j < a i j (s • x + t • y)
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact calc
        b i j = s * b i j + t * b i j := by rw [← add_mul, hst, one_mul]
        _ < _ := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hs)
          (mul_le_mul_of_nonneg_left hy ht.le)
    | inr j => exact (hB i j).convex.openSegment_subset hx hy
  let J := ι × ((i : ι) → κ i ⊕ τ i)
  let W (j : J) := {x ∈ D j.1 | ∀ i, x ∈ U i (j.2 i)}
  let F (j : J) := D j.1 ∩ ⋂ i, V i (j.2 i)
  have hw (x : E) : x ∈ S ↔ ∃ j, x ∈ W j := by
    simp only [hmem, hu]
    constructor
    · rintro ⟨⟨k, hk⟩, h⟩
      choose σ hσ using h
      exact ⟨(k, σ), hk, hσ⟩
    · rintro ⟨⟨k, σ⟩, hk, hσ⟩
      exact ⟨⟨k, hk⟩, fun i => ⟨σ i, hσ i⟩⟩
  refine ⟨{j : J // (W j).Nonempty}, inferInstance, fun j => F j,
    fun j => (hD _).inter (IsPolyhedralSet.iInter fun i => hv i (j.val.2 i)), ?_⟩
  ext y
  rw [mem_iUnion]
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := (hw y).mp hy
    exact ⟨⟨j, y, hj⟩, hj.1, mem_iInter.mpr fun i => huv i _ (hj.2 i)⟩
  · rintro ⟨⟨j, x, hx⟩, hy, hvy⟩
    have hs : openSegment ℝ x y ⊆ S := fun z hz => (hw z).mpr
      ⟨j, (hD j.1).convex.openSegment_subset hx.1 hy hz, fun i =>
        hseg i (j.2 i) x y (hx.2 i) (mem_iInter.mp hvy i) hz⟩
    exact (hS.closure_subset_iff.mpr hs) (segment_subset_closure_openSegment (right_mem_segment ..))

private theorem closed_subdiff_graph (hf : IsProperFunction f) (hl : LowerSemicontinuous f) :
    IsClosed (setValuedGraph (convexSubdiff f)) := by
  let φ (y : H) (p : WithLp 2 (H × H)) := (p.fst, (f y).toReal - ⟪p.snd, y - p.fst⟫)
  have he : setValuedGraph (convexSubdiff f) =
      ⋂ y : effectiveDomain f, φ y ⁻¹' realEpigraph f := by
    ext ⟨⟨x, u⟩⟩
    rw [mem_setValuedGraph, mem_iInter]
    have hiff (hx : x ∈ effectiveDomain f) (y : effectiveDomain f) :
        WithLp.toLp 2 (x, u) ∈ φ y ⁻¹' realEpigraph f ↔
          (f x).toReal + ⟪u, y.val - x⟫ ≤ (f y).toReal := by
      change f x ≤ ↑((f y).toReal - ⟪u, y.val - x⟫) ↔ _
      rw [← hf.coe_toReal hx, EReal.coe_le_coe_iff, le_sub_iff_add_le, EReal.toReal_coe]
    refine ⟨fun h y => (hiff h.1 y).mpr
      ((mem_convexSubdiff_iff_on_domain hf h.1).mp h y y.property), fun h => ?_⟩
    obtain ⟨z, hz⟩ := hf.nonempty
    have hx : x ∈ effectiveDomain f := mem_effectiveDomain_iff_exists_mem_realEpigraph.mpr
      ⟨(f z).toReal - ⟪u, z - x⟫, h ⟨z, hz⟩⟩
    exact subgradient_of_support_on_domain hf hx fun y hy => (hiff hx ⟨y, hy⟩).mp (h _)
  rw [he]
  exact isClosed_iInter fun _ => (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl).preimage
    (by unfold φ; fun_prop)

variable [FiniteDimensional ℝ H]

private theorem PLQPiece.shifted_graph (P : PLQPiece f) :
    IsFiniteUnionOfPolyhedra {p : WithLp 2 (H × H) |
      p.snd - (P.A p.fst - P.b) ∈ convexSubdiff (convexIndicator P.cell) p.fst} := by
  by_cases hne : P.cell.Nonempty
  · let X := WithLp.fstL 2 ℝ H H
    let Y := WithLp.sndL 2 ℝ H H
    let L := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
      (X.prod (Y - P.A.comp X))
    let v := WithLp.toLp 2 ((0 : H), P.b)
    have hp := isPolyhedralFunction_convexIndicator_iff.mpr P.polyhedral
    obtain ⟨ι, _, C, hC, hG⟩ :=
      hp.convexSubdiff_graph (isProperFunction_convexIndicator_iff.mpr hne)
    refine ⟨ι, inferInstance, fun i => (fun p => L p + v) ⁻¹' C i, fun i => ?_, ?_⟩
    · obtain ⟨κ, _, a, b, he⟩ := hC i
      refine ⟨κ, inferInstance, fun j => (a j).comp L, fun j => b j - a j v, ?_⟩
      ext p
      simp [he, le_sub_iff_add_le]
    · ext ⟨⟨x, u⟩⟩
      rw [← preimage_iUnion, ← hG]
      change u - (P.A x - P.b) ∈ convexSubdiff (convexIndicator P.cell) x ↔
        u - P.A x + P.b ∈ convexSubdiff (convexIndicator P.cell) (x + 0)
      rw [add_zero, sub_sub_eq_add_sub, add_sub_right_comm]
  · refine ⟨Empty, inferInstance, Empty.elim, (fun i => nomatch i), ?_⟩
    ext p
    simp [mem_convexSubdiff_convexIndicator_iff, not_nonempty_iff_eq_empty.mp hne]

theorem IsPiecewiseLinearQuadratic.convexSubdiff_graph (hf : IsPiecewiseLinearQuadratic f) :
    IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff f)) := by
  obtain ⟨ι, _, P, hdom⟩ := hf.pieces
  refine finiteUnion_of_closed_incidence (closed_subdiff_graph hf.proper hf.lsc)
    (fun i => (WithLp.fstL 2 ℝ H H) ⁻¹' (P i).cell) _
    (fun i => (P i).polyhedral.preimage _) (fun i => (P i).shifted_graph) ?_
  rintro ⟨⟨x, u⟩⟩
  rw [mem_setValuedGraph, mem_convexSubdiff_iff_of_plq_cover hf.proper hf.convex P hdom,
    hdom, mem_iUnion]
  rfl

end Optimlib
