/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.PolyhedralVertex
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Convex.Between

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace Pointwise

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def linealitySpace (P : Set E) : Submodule ℝ E :=
  PointedCone.lineal (R := ℝ)
    { carrier := recessionCone P
      zero_mem' := zero_mem_recessionCone P
      add_mem' := fun hv hw => add_mem_recessionCone hv hw
      smul_mem' := fun t _ hv => smul_mem_recessionCone t.val_nonneg hv }

theorem coe_linealitySpace (P : Set E) :
    (linealitySpace P : Set E) = recessionCone P ∩ -recessionCone P := rfl

theorem mem_linealitySpace {P : Set E} {v : E} :
    v ∈ linealitySpace P ↔ v ∈ recessionCone P ∧ -v ∈ recessionCone P := Iff.rfl

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

namespace Mixed

variable {κ τ : Type*} {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}

theorem linealitySpace_polyhedron (hne : (polyhedron B d A b).Nonempty) :
    linealitySpace (polyhedron B d A b) = B.ker ⊓ A.ker := by
  ext v
  rw [mem_linealitySpace, recessionCone_polyhedron hne]
  change (B v ≤ 0 ∧ A v = 0) ∧ (B (-v) ≤ 0 ∧ A (-v) = 0) ↔ B v = 0 ∧ A v = 0
  rw [map_neg, map_neg, neg_nonpos, neg_eq_zero]
  exact ⟨fun h => ⟨le_antisymm h.1.1 h.2.1, h.1.2⟩,
    fun h => ⟨⟨h.1.le, h.2⟩, ⟨h.1.ge, h.2⟩⟩⟩

private theorem ray_or_fewer_slack [Fintype κ] {x v : X} (hx : x ∈ polyhedron B d A b)
    (hA : A v = 0) (hB : ∀ i, B x i = d i → B v i = 0) :
    v ∈ recessionCone (polyhedron B d A b) ∨
      ∃ t : ℝ, 0 < t ∧ x + t • v ∈ polyhedron B d A b ∧
        {i | B (x + t • v) i < d i} ⊂ {i | B x i < d i} := by
  rcases {i | 0 < B v i}.eq_empty_or_nonempty with he | hne
  · left
    rw [recessionCone_polyhedron ⟨x, hx⟩]
    exact ⟨fun i => le_of_not_gt fun hi => he.subset (show i ∈ {i | 0 < B v i} from hi), hA⟩
  right
  let step (i : κ) := (d i - B x i) / B v i
  obtain ⟨j, hj, hmin⟩ := Set.exists_min_image _ step (Set.toFinite _) hne
  change 0 < B v j at hj
  have hslack : B x j < d j := lt_of_le_of_ne (hx.1 j) fun e => hj.ne' (hB j e)
  have ht : 0 < step j := div_pos (sub_pos.mpr hslack) hj
  have hrow (i : κ) : B (x + step j • v) i = B x i + step j * B v i := by
    rw [map_add, map_smul]; rfl
  refine ⟨step j, ht, ⟨?_, ?_⟩, ?_⟩
  · intro i
    change B (x + step j • v) i ≤ d i
    rw [hrow]
    rcases le_or_gt (B v i) 0 with hi | hi
    · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hi)).trans (hx.1 i)
    · exact le_sub_iff_add_le'.mp ((le_div_iff₀ hi).mp (hmin i hi))
  · rw [map_add, map_smul, hA, smul_zero, add_zero, hx.2]
  · constructor
    · intro i hi
      refine lt_of_le_of_ne (show B x i ≤ d i from hx.1 i) fun e => ?_
      change B (x + step j • v) i < d i at hi
      rw [hrow, hB i e, mul_zero, add_zero, e] at hi
      exact lt_irrefl _ hi
    · intro hsub
      have h : B (x + step j • v) j < d j := hsub hslack
      rw [hrow, show step j * B v j = d j - B x j from div_mul_cancel₀ _ hj.ne',
        add_sub_cancel] at h
      exact lt_irrefl _ h

end Mixed

variable {P : Set X}

private theorem convexHull_add_recessionCone_subset (hc : Convex ℝ P) {V : Set X} (hV : V ⊆ P) :
    convexHull ℝ V + recessionCone P ⊆ P := by
  refine Set.add_subset_iff.mpr fun x hx v hv => ?_
  simpa only [one_smul] using hv x (convexHull_min hV hc hx) 1 zero_le_one

theorem IsPolyhedralSet.eq_convexHull_extremePoints_add_recessionCone (hP : IsPolyhedralSet P)
    (hL : linealitySpace P = ⊥) : P = convexHull ℝ (P.extremePoints ℝ) + recessionCone P := by
  refine Set.Subset.antisymm ?_ (convexHull_add_recessionCone_subset hP.convex extremePoints_subset)
  obtain ⟨κ, τ, _, _, B, d, A, b, rfl⟩ := isPolyhedralSet_iff_exists_polyhedron.mp hP
  let S := Mixed.polyhedron B d A b
  let C := convexHull ℝ (S.extremePoints ℝ) + recessionCone S
  intro x hx
  induction x using (measure fun y => {i | B y i < d i}.ncard).wf.induction
  rename_i x ih
  by_cases he : x ∈ S.extremePoints ℝ
  · exact Set.subset_add_left _ (zero_mem_recessionCone S) (subset_convexHull ℝ _ he)
  replace he := mt (Mixed.mem_extremePoints_iff_activeKer hx).mpr he
  push Not at he
  obtain ⟨v, hA, hB, hv⟩ := he
  have side (u : X) (ha : A u = 0) (hb : ∀ i, B x i = d i → B u i = 0) :
      u ∈ recessionCone S ∨ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ C := by
    rcases Mixed.ray_or_fewer_slack hx ha hb with hu | ⟨t, ht, hy, hlt⟩
    · exact Or.inl hu
    · exact Or.inr ⟨t, ht, ih _ (Set.ncard_lt_ncard hlt) hy⟩
  have back {u : X} {t : ℝ} (hu : -u ∈ recessionCone S) (ht : 0 < t)
      (hy : x + t • u ∈ C) : x ∈ C := by
    obtain ⟨z, hz, r, hr, heq⟩ := Set.mem_add.mp hy
    refine Set.mem_add.mpr ⟨z, hz, r + t • -u,
      add_mem_recessionCone hr (smul_mem_recessionCone ht.le hu), ?_⟩
    rw [← add_assoc, heq, smul_neg, add_neg_cancel_right]
  have hm := side (-v) (by rw [map_neg, hA, neg_zero]) (fun i hi => by
    rw [map_neg, PiLp.neg_apply, hB i hi, neg_zero])
  rcases side v hA hB with hp | ⟨s, hs, hp⟩ <;> rcases hm with hm | ⟨t, ht, hm⟩
  · exact (hv ((Submodule.eq_bot_iff _).mp hL v ⟨hp, hm⟩)).elim
  · exact back (by rwa [neg_neg]) ht hm
  · exact back hm hs hp
  · have hc : Convex ℝ C := (convex_convexHull _ _).add (convex_recessionCone _)
    apply hc.mem_of_wbtw (wbtw_smul_vadd_smul_vadd_of_nonneg_of_nonpos x v hs.le
      (neg_nonpos.mpr ht.le))
    · rwa [vadd_eq_add, add_comm]
    · rwa [vadd_eq_add, add_comm, neg_smul, ← smul_neg]

variable [FiniteDimensional ℝ X]

theorem eq_orthogonalSlice_add_linealitySpace (P : Set X) :
    P = (P ∩ (linealitySpace P)ᗮ) + (linealitySpace P : Set X) := by
  let L := linealitySpace P
  refine Set.Subset.antisymm ?_ (Set.add_subset_iff.mpr ?_)
  · intro x hx
    have hl := L.starProjection_apply_mem x
    have hs := (mem_linealitySpace.mp hl).2 x hx 1 zero_le_one
    exact ⟨_, ⟨by simpa only [one_smul, ← sub_eq_add_neg] using hs,
      Submodule.sub_starProjection_mem_orthogonal x⟩, _, hl, sub_add_cancel _ _⟩
  · intro x hx v hv
    simpa only [one_smul] using (mem_linealitySpace.mp hv).1 x hx.1 1 zero_le_one

theorem IsPolyhedralSet.orthogonalSlice (hP : IsPolyhedralSet P) :
    IsPolyhedralSet (P ∩ (linealitySpace P)ᗮ) := by
  rw [← Submodule.ker_starProjection]
  exact hP.inter (IsPolyhedralSet.eq (linealitySpace P).starProjection 0)

theorem IsPolyhedralSet.linealitySpace_orthogonalSlice (hP : IsPolyhedralSet P)
    (hne : P.Nonempty) : linealitySpace (P ∩ (linealitySpace P)ᗮ) = ⊥ := by
  have hQ := (hne.mono (eq_orthogonalSlice_add_linealitySpace P).subset).of_add_left
  have hsub := recessionCone_mono hQ Set.inter_subset_left hP.isClosed hP.convex
  refine (Submodule.eq_bot_iff _).mpr fun v hv => ?_
  obtain ⟨hp, hm⟩ := mem_linealitySpace.mp hv
  apply Submodule.disjoint_def.mp (linealitySpace P).orthogonal_disjoint v ⟨hsub hp, hsub hm⟩
  obtain ⟨x, hx⟩ := hQ
  simpa using (linealitySpace P)ᗮ.sub_mem (hp x hx 1 zero_le_one).2 hx.2

theorem IsPolyhedralSet.eq_convexHull_slice_extremePoints_add_recessionCone (hP : IsPolyhedralSet P)
    (hne : P.Nonempty) :
    P = convexHull ℝ ((P ∩ (linealitySpace P)ᗮ).extremePoints ℝ) + recessionCone P := by
  have hs := eq_orthogonalSlice_add_linealitySpace P
  have hQ := (hne.mono hs.subset).of_add_left
  have hsub := recessionCone_mono hQ Set.inter_subset_left hP.isClosed hP.convex
  have he := hP.orthogonalSlice.eq_convexHull_extremePoints_add_recessionCone
    (hP.linealitySpace_orthogonalSlice hne)
  refine Set.Subset.antisymm (hs.subset.trans ?_) (convexHull_add_recessionCone_subset hP.convex
    (extremePoints_subset.trans Set.inter_subset_left))
  conv_lhs => rw [he, add_assoc]
  exact Set.add_subset_add_left (Set.add_subset_iff.mpr fun _ hr _ hl =>
    add_mem_recessionCone (hsub hr) (mem_linealitySpace.mp hl).1)

end Optimlib
