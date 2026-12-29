/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Farkas
public import Optimlib.Convex.PolyhedralImage

/-!
# Height slices of a generated cone

Lift points to height one and directions to height zero. The unit slice gives the
sum of the convex and conic hulls. For finite generators, a nonempty unit slice
has the zero slice as its recession cone.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Optimlib

section Slices

variable {E : Type*} {V R : Set E}

/-- The homogeneous generators for a set of points `V` and a set of directions `R`. -/
def liftedGenerators (V R : Set E) : Set (E × ℝ) :=
  (fun v => (v, 1)) '' V ∪ (fun r => (r, 0)) '' R

private theorem finite_liftedGenerators (hV : V.Finite) (hR : R.Finite) :
    (liftedGenerators V R).Finite :=
  (hV.image _).union (hR.image _)

variable [AddCommGroup E] [Module ℝ E] {x : E}

/-- The directions contribute only to the first coordinate of a conic combination. -/
private theorem mem_hull_liftedGenerators {t : ℝ} :
    (x, t) ∈ PointedCone.hull ℝ (liftedGenerators V R) ↔
      ∃ y : E, (y, t) ∈ PointedCone.hull ℝ ((fun v => (v, (1 : ℝ))) '' V) ∧
        ∃ d ∈ PointedCone.hull ℝ R, y + d = x := by
  let L := LinearMap.inl (Nonneg ℝ) E ℝ
  have hL : Submodule.span (Nonneg ℝ) ((fun r => (r, (0 : ℝ))) '' R) =
      Submodule.map L (PointedCone.hull ℝ R) := (Submodule.map_span L R).symm
  rw [liftedGenerators, PointedCone.hull, Submodule.span_union, hL, Submodule.mem_sup]
  constructor
  · rintro ⟨⟨y, s⟩, hy, _, ⟨d, hd, rfl⟩, he⟩
    change (y + d, s + 0) = (x, t) at he
    rw [add_zero, Prod.mk_inj] at he
    exact ⟨y, he.2 ▸ hy, d, hd, he.1⟩
  · rintro ⟨y, hy, d, hd, rfl⟩
    exact ⟨(y, t), hy, (d, 0), ⟨d, hd, rfl⟩, Prod.ext rfl (add_zero t)⟩

/-- The height of a combination of lifted points is its total weight. -/
private theorem exists_lifted_weights {t : ℝ}
    (hx : (x, t) ∈ PointedCone.hull ℝ ((fun v => (v, (1 : ℝ))) '' V)) :
    ∃ (s : Finset V) (w : V → ℝ), (∀ i ∈ s, 0 ≤ w i) ∧
      ∑ i ∈ s, w i = t ∧ ∑ i ∈ s, w i • (i : E) = x := by
  rw [Set.image_eq_range, PointedCone.hull, Finsupp.mem_span_range_iff_exists_finsupp] at hx
  obtain ⟨c, hc⟩ := hx
  change ∑ i ∈ c.support, (c i).val • ((i : E), (1 : ℝ)) = (x, t) at hc
  rw [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum] at hc
  refine ⟨c.support, fun i => (c i).val, fun i _ => (c i).val_nonneg, ?_, hc.1⟩
  simpa only [Prod.smul_mk, smul_eq_mul, mul_one] using hc.2

/-- The height-one slice consists of a convex combination plus a conic combination.
No closure or nonemptiness hypothesis is required. -/
theorem mem_hull_liftedGenerators_one :
    (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (liftedGenerators V R) ↔
      x ∈ convexHull ℝ V + (PointedCone.hull ℝ R : Set E) := by
  rw [mem_hull_liftedGenerators, Set.mem_add]
  constructor
  · rintro ⟨y, hy, hd⟩
    obtain ⟨s, w, hw, ht, rfl⟩ := exists_lifted_weights hy
    exact ⟨_, (convex_convexHull ℝ V).sum_mem hw ht
      (fun i _ => subset_convexHull ℝ V i.property), hd⟩
  · rintro ⟨y, hy, hd⟩
    refine ⟨y, ?_, hd⟩
    let C := PointedCone.hull ℝ ((fun v => (v, (1 : ℝ))) '' V)
    have hsub : convexHull ℝ V ⊆ {z | (z, (1 : ℝ)) ∈ C} := by
      refine convexHull_min (fun v hv => PointedCone.subset_hull ⟨v, hv, rfl⟩) ?_
      intro u hu v hv a b ha hb hab
      have h := C.convex (show (u, (1 : ℝ)) ∈ C from hu)
        (show (v, (1 : ℝ)) ∈ C from hv) ha hb hab
      change (a • u + b • v, (1 : ℝ)) ∈ C
      simpa only [SetLike.mem_coe, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, hab] using h
    exact hsub hy

/-- At height zero all nonnegative weights of lifted points must vanish. -/
theorem mem_hull_liftedGenerators_zero :
    (x, (0 : ℝ)) ∈ PointedCone.hull ℝ (liftedGenerators V R) ↔
      x ∈ PointedCone.hull ℝ R := by
  rw [mem_hull_liftedGenerators]
  constructor
  · rintro ⟨y, hy, d, hd, rfl⟩
    obtain ⟨s, w, hw, ht, rfl⟩ := exists_lifted_weights hy
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hw).mp ht
    rw [Finset.sum_eq_zero (fun i hi => by rw [hz i hi, zero_smul]), zero_add]
    exact hd
  · exact fun hx => ⟨0, Submodule.zero_mem _, x, hx, zero_add x⟩

end Slices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P V R : Set E}

/-- In any finite representation of a nonempty set, the generated cone is exactly
its recession cone. The listed directions need not be extreme or irredundant. -/
theorem recessionCone_eq_pointedCone_hull (hne : P.Nonempty)
    (hV : V.Finite) (hR : R.Finite)
    (he : P = convexHull ℝ V + (PointedCone.hull ℝ R : Set E)) :
    recessionCone P = (PointedCone.hull ℝ R : Set E) := by
  let K := PointedCone.hull ℝ (liftedGenerators V R)
  have hslice (x : E) : (x, (1 : ℝ)) ∈ K ↔ x ∈ P := by
    rw [he, mem_hull_liftedGenerators_one]
  ext d
  constructor
  · intro hd
    obtain ⟨x, hx⟩ := hne
    have hclosed : IsClosed (K : Set (E × ℝ)) :=
      isClosed_pointedCone_hull (finite_liftedGenerators hV hR)
    have hdir : (d, (0 : ℝ)) ∈ recessionCone (K : Set (E × ℝ)) := by
      apply (mem_recessionCone_iff_of_mem hclosed K.convex ((hslice x).mpr hx)).mpr
      intro t ht
      rw [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
      exact (hslice _).mpr (hd x hx t ht)
    apply (mem_hull_liftedGenerators_zero (V := V)).mp
    simpa only [one_smul, zero_add, SetLike.mem_coe] using hdir 0 (Submodule.zero_mem K) 1 zero_le_one
  · intro hd x hx t ht
    rw [he] at hx ⊢
    obtain ⟨v, hv, r, hr, rfl⟩ := Set.mem_add.mp hx
    rw [add_assoc]
    exact Set.add_mem_add hv (Submodule.add_mem _ hr (PointedCone.smul_mem _ ht hd))

variable [FiniteDimensional ℝ E]

/-- A finitely generated cone is the linear image of a nonnegative orthant. -/
theorem IsPolyhedralSet.pointedCone_hull (hR : R.Finite) :
    IsPolyhedralSet (PointedCone.hull ℝ R : Set E) := by
  let := hR.fintype
  let L := (Fintype.linearCombination ℝ (fun i : R => (i : E))).toContinuousLinearMap
  have horth : IsPolyhedralSet (Set.Ici (0 : R → ℝ)) := by
    convert IsPolyhedralSet.of_forall
      (fun i : R => -(ContinuousLinearMap.proj i : (R → ℝ) →L[ℝ] ℝ)) (fun _ => 0) using 1
    ext w
    change (∀ i, 0 ≤ w i) ↔ ∀ i, -w i ≤ 0
    simp
  convert horth.image L using 1
  ext x
  conv_lhs =>
    rw [SetLike.mem_coe, PointedCone.hull, ← Subtype.range_coe (s := R),
      Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨fun i => (c i).val, fun i => (c i).val_nonneg, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨fun i => ⟨w i, hw i⟩, rfl⟩

/-- A finite convex hull plus a finite conic hull is polyhedral, by slicing the
homogeneous cone at height one and projecting to the original space. -/
theorem IsPolyhedralSet.convexHull_add_pointedCone_hull (hV : V.Finite) (hR : R.Finite) :
    IsPolyhedralSet (convexHull ℝ V + (PointedCone.hull ℝ R : Set E)) := by
  have hK := IsPolyhedralSet.pointedCone_hull (finite_liftedGenerators hV hR)
  convert (hK.inter (IsPolyhedralSet.eq (ContinuousLinearMap.snd ℝ E ℝ) 1)).fst using 1
  ext x
  simp [Set.mem_image, Prod.exists, mem_hull_liftedGenerators_one]

end Optimlib
