/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Convex.Biconjugate
public import Optimlib.Convex.PolyhedralImage

/-!
# Polyhedral functions and their conjugates

The rows with nonzero height coefficient give a finite maximum on the domain.
The conjugate epigraph is the projection of the Farkas certificates for the
original epigraph, with normal `(u, -1)`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

section Representation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → EReal}

/-- Polyhedrality concerns the real epigraph and does not imply properness. -/
def IsPolyhedralFunction (f : E → EReal) : Prop := IsPolyhedralSet (realEpigraph f)

/-- Projecting out the height gives the polyhedral effective domain. -/
theorem IsPolyhedralFunction.effectiveDomain (hp : IsPolyhedralFunction f) :
    IsPolyhedralSet (effectiveDomain f) := by
  convert IsPolyhedralSet.fst hp using 1
  ext x
  simp [mem_effectiveDomain_iff_exists_mem_realEpigraph, Set.mem_image, Prod.exists]

/-- The indicator has a polyhedral epigraph exactly for a polyhedral set. -/
theorem isPolyhedralFunction_convexIndicator_iff {C : Set E} :
    IsPolyhedralFunction (convexIndicator C) ↔ IsPolyhedralSet C := by
  refine ⟨fun hp => by simpa using hp.effectiveDomain, fun hC => ?_⟩
  have h := hC.preimage (ContinuousLinearMap.fst ℝ E ℝ)
  unfold IsPolyhedralFunction
  convert h.inter (IsPolyhedralSet.halfSpace (-ContinuousLinearMap.snd ℝ E ℝ) 0) using 1
  ext ⟨x, t⟩
  by_cases hx : x ∈ C <;> simp [mem_realEpigraph, hx]

/-- On its domain a proper polyhedral function is a finite, nonempty maximum of
continuous affine functions. Rows independent of the height restrict only the domain. -/
private theorem exists_affine_max (hf : IsProperFunction f) (hp : IsPolyhedralFunction f) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ),
      ∀ x ∈ effectiveDomain f, f x = ↑(⨆ i, a i x + b i) := by
  classical
  obtain ⟨ι, _, A, b, hA⟩ := hp
  let g (i : ι) := (A i).comp (ContinuousLinearMap.inl ℝ E ℝ)
  let c (i : ι) := A i (0, -1)
  have rows (x : E) (t : ℝ) : f x ≤ ↑t ↔ ∀ i, g i x - b i ≤ t * c i := by
    change (x, t) ∈ realEpigraph f ↔ _
    rw [hA, Set.mem_ofPred_eq]
    refine forall_congr' fun i => ?_
    rw [show (x, t) = (x, (0 : ℝ)) - t • (0, (-1 : ℝ)) by simp, map_sub, map_smul,
      sub_le_comm]
    rfl
  obtain ⟨z, hz⟩ := hf.nonempty
  let s := (f z).toReal
  have hs : (s : EReal) = f z := hf.coe_toReal hz
  have hnonneg (i : ι) : 0 ≤ c i := by
    by_contra! hi
    let r := (g i z - b i) / c i
    have h := (rows z (max s (r + 1))).mp
      (hs.ge.trans (EReal.coe_le_coe (le_max_left _ _))) i
    exact (lt_add_one r).not_ge ((le_max_right _ _).trans ((le_div_iff_of_neg hi).mpr h))
  have hfail : ¬ f z ≤ ↑(s - 1) := by
    rw [← hs, EReal.coe_le_coe_iff]
    linarith
  rw [rows] at hfail
  obtain ⟨i, hi⟩ := not_forall.mp hfail
  have hpos : 0 < c i := by linarith [(rows z s).mp hs.ge i]
  let I := {i // 0 < c i}
  let : Nonempty I := ⟨⟨i, hpos⟩⟩
  let a (j : I) := (c j)⁻¹ • g j
  let d (j : I) := -(c j)⁻¹ * b j
  refine ⟨I, inferInstance, inferInstance, a, d, fun x hx => ?_⟩
  rw [← hf.coe_toReal hx, EReal.coe_eq_coe_iff]
  apply eq_of_forall_ge_iff
  intro t
  rw [← EReal.coe_le_coe_iff, hf.coe_toReal hx, rows,
    ciSup_le_iff (Finite.bddAbove_range _)]
  have row (j : I) : a j x + d j ≤ t ↔ g j x - b j ≤ t * c j := by
    change (c j)⁻¹ * g j x + -(c j)⁻¹ * b j ≤ t ↔ _
    rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, ← div_eq_inv_mul, div_le_iff₀ j.property]
  constructor
  · exact fun h j => (row j).mpr (h j)
  · intro h j
    rcases (hnonneg j).eq_or_lt with hj | hj
    · simpa only [← hj, mul_zero] using (rows x _).mp (hf.coe_toReal hx).ge j
    · exact (row ⟨j, hj⟩).mp (h _)

/-- A proper function is polyhedral iff it is a finite maximum on a nonempty
polyhedron and infinite elsewhere. The finite index type is nonempty, so the
real supremum in this description is a maximum. -/
theorem isPolyhedralFunction_iff_affine_max (hf : IsProperFunction f) :
    IsPolyhedralFunction f ↔ ∃ C : Set E, C.Nonempty ∧ IsPolyhedralSet C ∧
      ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ),
        (∀ x ∈ C, f x = ↑(⨆ i, a i x + b i)) ∧ ∀ x ∉ C, f x = ⊤ := by
  constructor
  · intro hp
    obtain ⟨ι, hι, hn, a, b, h⟩ := exists_affine_max hf hp
    exact ⟨_, hf.nonempty, hp.effectiveDomain, ι, hι, hn, a, b, h,
      fun x hx => not_not.mp (mt mem_effectiveDomain.mpr hx)⟩
  · rintro ⟨C, _, hC, ι, _, _, a, b, h, hout⟩
    let X := ContinuousLinearMap.fst ℝ E ℝ
    let T := ContinuousLinearMap.snd ℝ E ℝ
    have hrows := IsPolyhedralSet.of_forall (fun i => (a i).comp X - T) (fun i => -b i)
    unfold IsPolyhedralFunction
    convert (hC.preimage X).inter hrows using 1
    ext ⟨x, t⟩
    change f x ≤ ↑t ↔ x ∈ C ∧ ∀ i, a i x - t ≤ -b i
    by_cases hx : x ∈ C
    · rw [h x hx, EReal.coe_le_coe_iff, ciSup_le_iff (Finite.bddAbove_range _),
        and_iff_right hx]
      exact forall_congr' fun i => by constructor <;> intro <;> linarith
    · simp [hx, hout x hx]

end Representation

section Conjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {f : H → EReal}

/-- The same rows describe the primal epigraph and certify every upper bound on
the conjugate. The `WithLp 2` coordinates permit the use of a Hilbert adjoint. -/
theorem IsPolyhedralFunction.exists_epigraph_farkas (hp : IsPolyhedralFunction f)
    (hf : IsProperFunction f) :
    ∃ (ι : Type) (_ : Fintype ι) (B : WithLp 2 (H × ℝ) →L[ℝ] EuclideanSpace ℝ ι)
      (d : EuclideanSpace ℝ ι), (∀ p, p.ofLp ∈ realEpigraph f ↔ B p ≤ d) ∧
      ∀ (u : H) (r : ℝ), fenchelConjugate f u ≤ ↑r ↔
        ∃ μ, 0 ≤ μ ∧ B.adjoint μ = WithLp.toLp 2 (u, (-1 : ℝ)) ∧ ⟪μ, d⟫ ≤ r := by
  let e := WithLp.prodContinuousLinearEquiv 2 ℝ H ℝ
  obtain ⟨ι, hι, B, d, h⟩ := (IsPolyhedralSet.preimage hp e.toContinuousLinearMap).exists_le
  have rows (p : WithLp 2 (H × ℝ)) : p.ofLp ∈ realEpigraph f ↔ B p ≤ d := Set.ext_iff.mp h p
  refine ⟨ι, hι, B, d, rows, fun u r => ?_⟩
  let a := WithLp.toLp 2 (u, (-1 : ℝ))
  have pairing (p : WithLp 2 (H × ℝ)) : ⟪a, p⟫ ≤ r ↔ ⟪u, p.fst⟫ - r ≤ p.snd := by
    rw [WithLp.prod_inner_apply]
    change ⟪u, p.fst⟫ + ⟪(-1 : ℝ), p.snd⟫ ≤ r ↔ _
    rw [Real.inner_apply, neg_one_mul, ← sub_eq_add_neg, sub_le_comm]
  rw [fenchelConjugate_le_coe_iff]
  constructor
  · intro hminor
    obtain ⟨z, hz⟩ := hf.nonempty
    obtain ⟨s, hs⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hz
    let A : WithLp 2 (H × ℝ) →L[ℝ] EuclideanSpace ℝ Empty := 0
    have hne : (Mixed.polyhedron B d A 0).Nonempty :=
      ⟨WithLp.toLp 2 (z, s), (rows _).mp hs, rfl⟩
    have hvalid (p) (hp : p ∈ Mixed.polyhedron B d A 0) : ⟪a, p⟫ ≤ r :=
      (pairing p).mpr (EReal.coe_le_coe_iff.mp ((hminor p.fst).trans ((rows p).mpr hp.1)))
    obtain ⟨μ, ν, hμ, ha, hd⟩ := Mixed.affine_farkas hne hvalid
    exact ⟨μ, hμ, by simpa [A] using ha, by simpa using hd⟩
  · rintro ⟨μ, hμ, ha, hd⟩ y
    apply EReal.le_of_forall_lt_iff_le.mp
    intro t ht
    let p := WithLp.toLp 2 (y, t)
    have hp := (rows p).mp ht.le
    apply EReal.coe_le_coe
    apply (pairing p).mp
    change ⟪WithLp.toLp 2 (u, (-1 : ℝ)), p⟫ ≤ r
    rw [← ha, B.adjoint_inner_left]
    refine le_trans ?_ hd
    simp only [PiLp.inner_apply, Real.inner_apply]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (hμ i)

/-- The conjugate of a proper polyhedral function is polyhedral. The projection
eliminates the nonnegative multipliers, keeping the slope and the upper bound. -/
theorem IsPolyhedralFunction.fenchelConjugate (hp : IsPolyhedralFunction f)
    (hf : IsProperFunction f) : IsPolyhedralFunction (fenchelConjugate f) := by
  obtain ⟨ι, _, B, d, _, hdual⟩ := hp.exists_epigraph_farkas hf
  let M := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ
  let T := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ
  let F := B.adjoint.comp M
  have hμ := IsPolyhedralSet.le (-M) 0
  have he := IsPolyhedralSet.eq ((WithLp.sndL 2 ℝ H ℝ).comp F) (-1)
  have hr := IsPolyhedralSet.halfSpace ((innerSL ℝ d).comp M - T) 0
  let L := ((WithLp.fstL 2 ℝ H ℝ).comp F).prod T
  unfold IsPolyhedralFunction
  convert ((hμ.inter he).inter hr).image L using 1
  ext ⟨u, r⟩
  change Optimlib.fenchelConjugate f u ≤ ↑r ↔ ∃ p : EuclideanSpace ℝ ι × ℝ,
    ((-p.1 ≤ 0 ∧ (B.adjoint p.1).snd = -1) ∧ ⟪d, p.1⟫ - p.2 ≤ 0) ∧
      ((B.adjoint p.1).fst, p.2) = (u, r)
  rw [hdual]
  constructor
  · rintro ⟨μ, hμ, ha, hd⟩
    refine ⟨(μ, r), ⟨⟨neg_nonpos.mpr hμ, ?_⟩, ?_⟩, ?_⟩
    · rw [ha]; rfl
    · rw [sub_nonpos, real_inner_comm]; exact hd
    · rw [ha]; rfl
  · rintro ⟨⟨μ, t⟩, ⟨⟨hμ, ha⟩, hd⟩, heq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    refine ⟨μ, neg_nonpos.mp hμ, ?_, ?_⟩
    · exact (WithLp.ext_iff 2).mpr (Prod.ext rfl ha)
    · rw [real_inner_comm]; exact sub_nonpos.mp hd

end Conjugate

/-- The interval indicator gives a bounded, non-full-domain example. -/
theorem isPolyhedralFunction_convexIndicator_Icc_neg_one_one :
    IsPolyhedralFunction (convexIndicator (Set.Icc (-1 : ℝ) 1)) := by
  rw [isPolyhedralFunction_convexIndicator_iff]
  let I := ContinuousLinearMap.id ℝ ℝ
  convert (IsPolyhedralSet.halfSpace (-I) 1).inter (IsPolyhedralSet.halfSpace I 1) using 1
  ext x
  exact and_congr neg_le.symm Iff.rfl

/-- The endpoints of `[-1,1]` realize its support function. -/
theorem fenchelConjugate_convexIndicator_Icc_neg_one_one :
    fenchelConjugate (convexIndicator (Set.Icc (-1 : ℝ) 1)) = fun x : ℝ => (↑|x| : EReal) := by
  funext x
  rw [fenchelConjugate_convexIndicator]
  apply le_antisymm
  · refine iSup_le fun y => iSup_le fun hy => EReal.coe_le_coe ?_
    rw [Real.inner_apply]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)
  · by_cases hx : 0 ≤ x
    · refine le_iSup₂_of_le 1 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1) ?_
      simp [abs_of_nonneg hx]
    · refine le_iSup₂_of_le (-1) (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1) ?_
      simp [abs_of_neg (not_le.mp hx)]

private theorem proper_interval : IsProperFunction (convexIndicator (Set.Icc (-1 : ℝ) 1)) :=
  isProperFunction_convexIndicator_iff.mpr ⟨0, by norm_num⟩

/-- Absolute value is polyhedral by conjugation of the interval indicator. -/
theorem isPolyhedralFunction_abs : IsPolyhedralFunction (fun x : ℝ => (↑|x| : EReal)) := by
  rw [← fenchelConjugate_convexIndicator_Icc_neg_one_one]
  exact isPolyhedralFunction_convexIndicator_Icc_neg_one_one.fenchelConjugate proper_interval

/-- The conjugate of the absolute value is zero on `[-1,1]` and infinite outside it. -/
theorem fenchelConjugate_abs :
    fenchelConjugate (fun x : ℝ => (↑|x| : EReal)) = convexIndicator (Set.Icc (-1) 1) := by
  rw [← fenchelConjugate_convexIndicator_Icc_neg_one_one]
  have hp := isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  exact fenchelMoreau proper_interval (IsPolyhedralSet.convex hp)
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr (IsPolyhedralSet.isClosed hp))

end Optimlib
