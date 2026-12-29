/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.PolyhedralFunction
public import Optimlib.Variational.Coderivative

/-!
# The graph of a polyhedral subdifferential

Choose a set of epigraph rows on which to impose equality, and set all other
multipliers to zero. Each choice gives a polyhedron after projection. The union
is the whole subgradient graph, which need not be convex.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

/-- A finite union of polyhedra need not itself be a polyhedral set. -/
def IsFiniteUnionOfPolyhedra {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (C : ι → Set E), (∀ i, IsPolyhedralSet (C i)) ∧ S = ⋃ i, C i

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- An upper bound at each of the two arguments certifies Fenchel equality if
the bounds sum to the pairing. This avoids any choice of an infinite height. -/
private theorem mem_convexSubdiff_iff_exists_bound (hf : IsProperFunction f) (x u : H) :
    u ∈ convexSubdiff f x ↔
      ∃ t : ℝ, f x ≤ ↑t ∧ fenchelConjugate f u ≤ ↑(⟪u, x⟫ - t) := by
  constructor
  · intro hu
    refine ⟨_, (hf.coe_toReal hu.1).ge, ?_⟩
    rw [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), hf.coe_toReal hu.1, add_comm]
    exact ((fenchelYoung_eq_iff hf x u).mpr hu).ge
  · rintro ⟨t, hx, hu⟩
    apply (fenchelYoung_eq_iff hf x u).mp
    refine le_antisymm (fenchelYoung hf x u) ((add_le_add hx hu).trans ?_)
    rw [← EReal.coe_add, add_sub_cancel]

variable [FiniteDimensional ℝ H]

/-- At a feasible epigraph point the dual bound can be tight only if each
positive multiplier is attached to a tight row. Conversely these row conditions
make the dual bound exact. -/
private theorem dual_bound_iff_active {ι : Type*} [Fintype ι]
    {B : WithLp 2 (H × ℝ) →L[ℝ] EuclideanSpace ℝ ι} {d μ : EuclideanSpace ℝ ι}
    {p : WithLp 2 (H × ℝ)} {u : H} (hp : B p ≤ d) (hμ : 0 ≤ μ)
    (ha : B.adjoint μ = WithLp.toLp 2 (u, (-1 : ℝ))) :
    ⟪μ, d⟫ ≤ ⟪u, p.fst⟫ - p.snd ↔ ∀ i, μ i = 0 ∨ d i = B p i := by
  have hpair : ⟪μ, B p⟫ = ⟪u, p.fst⟫ - p.snd := by
    rw [← B.adjoint_inner_left, ha, WithLp.prod_inner_apply]
    change ⟪u, p.fst⟫ + ⟪(-1 : ℝ), p.snd⟫ = _
    rw [Real.inner_apply, neg_one_mul, sub_eq_add_neg]
  have hnn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ μ i * (d i - B p i) :=
    mul_nonneg (hμ i) (sub_nonneg.mpr (hp i))
  rw [← hpair, ← sub_nonpos, ← inner_sub_right, PiLp.inner_apply]
  simp only [Real.inner_apply, PiLp.sub_apply]
  rw [← and_iff_left (a := (∑ i, μ i * (d i - B p i)) ≤ 0) (Finset.sum_nonneg hnn),
    ← le_antisymm_iff, Finset.sum_eq_zero_iff_of_nonneg hnn]
  simp only [Finset.mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]

/-- The subgradient graph of a proper polyhedral function is a finite union of
polyhedra. The pieces may overlap: a tight row can have a zero multiplier. -/
theorem IsPolyhedralFunction.convexSubdiff_graph (hp : IsPolyhedralFunction f)
    (hf : IsProperFunction f) : IsFiniteUnionOfPolyhedra (setValuedGraph (convexSubdiff f)) := by
  classical
  obtain ⟨ι, _, B, d, rows, dual⟩ := hp.exists_epigraph_farkas hf
  let P (s : Set ι) := {p | B p ≤ d} ∩ ⋂ i : s, {p | B p i = d i}
  let D (s : Set ι) := {μ : EuclideanSpace ℝ ι | -μ ≤ 0} ∩
    {μ | (B.adjoint μ).snd = -1} ∩ ⋂ i : ↥(sᶜ), {μ : EuclideanSpace ℝ ι | μ i = 0}
  let X := WithLp.fstL 2 ℝ H ℝ
  let L := (WithLp.prodContinuousLinearEquiv 2 ℝ H H).symm.toContinuousLinearMap.comp
    (X.prodMap (X.comp B.adjoint))
  refine ⟨Set ι, inferInstance, fun s => L '' (P s ×ˢ D s), ?_, ?_⟩
  · intro s
    have hP : IsPolyhedralSet (P s) :=
      (IsPolyhedralSet.le B d).inter (IsPolyhedralSet.iInter fun i : s =>
        IsPolyhedralSet.eq ((EuclideanSpace.proj i.val).comp B) (d i))
    have hD : IsPolyhedralSet (D s) :=
      ((IsPolyhedralSet.le (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) 0).inter
        (IsPolyhedralSet.eq ((WithLp.sndL 2 ℝ H ℝ).comp B.adjoint) (-1))).inter
        (IsPolyhedralSet.iInter fun i : ↥(sᶜ) => IsPolyhedralSet.eq (EuclideanSpace.proj i.val) 0)
    exact (hP.prod hD).image L
  · ext ⟨⟨x, u⟩⟩
    rw [mem_setValuedGraph, mem_convexSubdiff_iff_exists_bound hf, Set.mem_iUnion]
    constructor
    · rintro ⟨t, hx, hu⟩
      let p := WithLp.toLp 2 (x, t)
      have hb := (rows p).mp hx
      obtain ⟨μ, hμ, ha, hd⟩ := (dual u _).mp hu
      have hcomp := (dual_bound_iff_active hb hμ ha).mp hd
      refine ⟨{i | B p i = d i}, (p, μ), ⟨⟨hb, Set.mem_iInter.mpr fun i => i.property⟩,
        ⟨⟨neg_nonpos.mpr hμ, ?_⟩, Set.mem_iInter.mpr fun i => ?_⟩⟩, ?_⟩
      · change (B.adjoint μ).snd = -1
        rw [ha]; rfl
      · exact (hcomp i).resolve_right fun h => i.property h.symm
      · change WithLp.toLp 2 (x, (B.adjoint μ).fst) = _
        rw [ha]; rfl
    · rintro ⟨s, ⟨p, μ⟩, ⟨⟨hb, hs⟩, ⟨⟨hμ, he⟩, hz⟩⟩, h⟩
      change WithLp.toLp 2 (p.fst, (B.adjoint μ).fst) = WithLp.toLp 2 (x, u) at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (WithLp.toLp.inj h)
      have ha : B.adjoint μ = WithLp.toLp 2 ((B.adjoint μ).fst, (-1 : ℝ)) :=
        (WithLp.ext_iff 2).mpr (Prod.ext rfl he)
      have hn : 0 ≤ μ := neg_nonpos.mp hμ
      refine ⟨p.snd, (rows p).mpr hb, (dual _ _).mpr
        ⟨μ, hn, ha, (dual_bound_iff_active hb hn ha).mpr fun i => ?_⟩⟩
      by_cases hi : i ∈ s
      · exact Or.inr (Eq.symm (Set.mem_iInter.mp hs ⟨i, hi⟩))
      · exact Or.inl (Set.mem_iInter.mp hz ⟨i, hi⟩)

end Optimlib
