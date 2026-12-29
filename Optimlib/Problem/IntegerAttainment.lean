/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.MinkowskiWeyl

/-!
# Attainment of linear costs on integer points

Split each recession coefficient into its integer and fractional parts. The
fractional parts leave only finitely many feasible integer representatives.
A lower bound on the integer costs rules out improvement along integer rays.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace

namespace Optimlib

open IntegerPolyhedron Matrix

variable {m n : Type*}

private def ιHom : (n → ℤ) →+ EuclideanSpace ℝ n where
  toFun := ι
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

variable [Fintype n]

private theorem finite_Z_of_isCompact {S : Set (EuclideanSpace ℝ n)} (hc : IsCompact S) :
    (Z S).Finite := by
  let box (i : n) := {k : ℤ | (k : ℝ) ∈ (fun x : EuclideanSpace ℝ n => x i) '' S}
  have hbox (i : n) : (box i).Finite := by
    have hi := hc.image (PiLp.continuous_apply 2 (fun _ : n => ℝ) i)
    obtain ⟨l, hl⟩ := hi.bddBelow
    obtain ⟨u, hu⟩ := hi.bddAbove
    exact (Set.finite_Icc ⌈l⌉ ⌊u⌋).subset fun _ hk =>
      ⟨Int.ceil_le.mpr (hl hk), Int.le_floor.mpr (hu hk)⟩
  exact (Set.Finite.pi' hbox).subset fun z hz i => ⟨ι z, hz, rfl⟩

/-- A compact subset of the cone suffices after removing an integer direction. -/
private theorem exists_compact_remainders {R : Set (n → ℤ)} (hR : R.Finite)
    {C : Set (EuclideanSpace ℝ n)} (hC : C = (PointedCone.hull ℝ (ι '' R) : Set _)) :
    ∃ K : Set (EuclideanSpace ℝ n), IsCompact K ∧ K ⊆ C ∧
      ∀ d ∈ C, ∃ w : n → ℤ, ι w ∈ C ∧ d - ι w ∈ K := by
  subst C
  let := hR.fintype
  let L := Fintype.linearCombination ℝ (fun i : R => ι i.val)
  have hmem (a : R → ℝ) (ha : 0 ≤ a) : L a ∈ PointedCone.hull ℝ (ι '' R) := by
    rw [show L a = ∑ i : R, a i • ι i.val from Fintype.linearCombination_apply ..]
    exact Submodule.sum_mem _ fun i _ => PointedCone.smul_mem _ (ha i)
      (PointedCone.subset_hull (Set.mem_image_of_mem ι i.property))
  refine ⟨L '' Set.Icc 0 1, isCompact_Icc.image L.continuous_of_finiteDimensional, ?_, ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact hmem a ha.1
  intro d hd
  obtain ⟨a, ha, rfl⟩ : ∃ a : R → ℝ, 0 ≤ a ∧ L a = d := by
    rw [SetLike.mem_coe, Set.image_eq_range, PointedCone.hull,
      Submodule.mem_span_range_iff_exists_fun] at hd
    obtain ⟨u, hu⟩ := hd
    exact ⟨fun i => (u i).val, fun i => (u i).val_nonneg, hu⟩
  let w := ∑ i : R, ⌊a i⌋ • i.val
  have hw : ι w = L (fun i => (⌊a i⌋ : ℝ)) := by
    change ιHom (∑ i : R, ⌊a i⌋ • i.val) = _
    simp only [map_sum, map_zsmul, L, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
    rfl
  refine ⟨w, ?_, fun i => Int.fract (a i),
    ⟨fun i => Int.fract_nonneg _, fun i => (Int.fract_lt_one _).le⟩, ?_⟩
  · rw [hw]
    exact hmem _ fun i => Int.cast_nonneg (Int.floor_nonneg.mpr (ha i))
  · rw [hw, ← map_sub]
    rfl

variable [Fintype m] {A : Matrix m n ℤ} {b : m → ℤ}

/-- The recession directions of a nonempty relaxation satisfy the homogeneous system. -/
theorem IntegerPolyhedron.recessionCone_P (hne : (P A b).Nonempty) :
    recessionCone (P A b) = P A 0 := by
  classical
  let M := (fromRows A (-1 : Matrix n n ℤ)).map (Int.castRingHom ℝ)
  let B := M.toEuclideanLin.toContinuousLinearMap
  let D : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ Empty := 0
  have h (u : m → ℤ) : P A u = Mixed.polyhedron B (ι (Sum.elim u (0 : n → ℤ))) D 0 := by
    rw [P_eq_mulVec_le]
    ext x
    exact ⟨fun hx => ⟨hx, rfl⟩, fun hx => hx.1⟩
  have hz : ι (Sum.elim (0 : m → ℤ) (0 : n → ℤ)) = 0 := by
    ext (i | j) <;> simp
  rw [h b] at hne ⊢
  rw [Mixed.recessionCone_polyhedron hne, h 0, hz]

/-- The feasible integer vectors are finitely many translates of the integer
recession directions. The representatives do not depend on the cost. -/
theorem IntegerPolyhedron.exists_finset_add_recessionCone (A : Matrix m n ℤ) (b : m → ℤ) :
    ∃ T : Finset (n → ℤ), Z (P A b) = (T : Set (n → ℤ)) + Z (recessionCone (P A b)) := by
  rcases (P A b).eq_empty_or_nonempty with h | hne
  · exact ⟨∅, by simp [h, Z]⟩
  obtain ⟨V, hV, he⟩ := (isPolyhedralSet_P A b).exists_finite_convexHull_add_recessionCone hne
  obtain ⟨R, hR, hgen⟩ := exists_integer_generators_nonneg_mulVec_le A
  have hrec : recessionCone (P A b) = (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ n)) := by
    rw [recessionCone_P hne, P, show integerPoint (0 : m → ℤ) = 0 by ext; simp [integerPoint]]
    exact hgen
  obtain ⟨K, hK, hsub, hred⟩ := exists_compact_remainders hR hrec
  have hfin := finite_Z_of_isCompact ((hV.isCompact_convexHull ℝ).add hK)
  refine ⟨hfin.toFinset, Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    rw [mem_Z_iff, he] at hz
    obtain ⟨x, hx, d, hd, hxd⟩ := Set.mem_add.mp hz
    obtain ⟨w, hw, hk⟩ := hred d hd
    refine Set.mem_add.mpr ⟨z - w, hfin.mem_toFinset.mpr ?_, w, hw, sub_add_cancel ..⟩
    refine Set.mem_add.mpr ⟨x, hx, d - ι w, hk, ?_⟩
    rw [← add_sub_assoc, hxd]
    exact (map_sub ιHom z w).symm
  · intro z hz
    obtain ⟨y, hy, w, hw, rfl⟩ := Set.mem_add.mp hz
    obtain ⟨x, hx, v, hv, hyx⟩ := Set.mem_add.mp (mem_Z_iff.mp (hfin.mem_toFinset.mp hy))
    rw [mem_Z_iff, he]
    refine Set.mem_add.mpr ⟨x, hx, v + ι w, add_mem_recessionCone (hsub hv) hw, ?_⟩
    rw [← add_assoc, hyx]
    exact (map_add ιHom y w).symm

/-- Any real linear cost bounded below on the nonempty integer feasible set attains
its minimum there. Neither total unimodularity nor boundedness of the set is required. -/
theorem integer_minimizers_nonempty_of_bddBelow {c : EuclideanSpace ℝ n}
    (hne : (Z (P A b)).Nonempty) (hb : BddBelow ((fun z => ⟪c, ι z⟫) '' Z (P A b))) :
    (minimizers (fun z => ⟪c, ι z⟫) (Z (P A b))).Nonempty := by
  obtain ⟨T, hT⟩ := exists_finset_add_recessionCone A b
  have hTne : T.Nonempty := by
    rw [hT] at hne
    exact Finset.coe_nonempty.mp hne.of_add_left
  obtain ⟨x, hx, hmin⟩ := minimizers_nonempty_of_finset (fun z => ⟪c, ι z⟫) hTne
  have hfeas : x ∈ Z (P A b) := by
    rw [hT]
    refine Set.mem_add.mpr ⟨x, hx, 0, ?_, add_zero x⟩
    rw [mem_Z_iff, show ι (0 : n → ℤ) = 0 from map_zero ιHom]
    exact zero_mem_recessionCone _
  refine ⟨x, hfeas, fun z hz => ?_⟩
  rw [hT] at hz
  obtain ⟨y, hy, d, hd, rfl⟩ := Set.mem_add.mp hz
  have hcost : 0 ≤ ⟪c, ι d⟫ := by
    obtain ⟨p, hp⟩ := hb
    by_contra! hneg
    obtain ⟨k, hk⟩ := exists_nat_gt ((⟪c, ι x⟫ - p) / -⟪c, ι d⟫)
    have he : ι (x + k • d) = ι x + (k : ℝ) • ι d := by
      rw [Nat.cast_smul_eq_nsmul]
      exact (map_add ιHom x (k • d)).trans (congrArg (ι x + ·) (map_nsmul ιHom k d))
    have hm : x + k • d ∈ Z (P A b) := by
      rw [mem_Z_iff, he]
      exact (mem_Z_iff.mp hd) _ hfeas _ (Nat.cast_nonneg _)
    have hle : p ≤ ⟪c, ι (x + k • d)⟫ := hp ⟨_, hm, rfl⟩
    rw [he, inner_add_right, real_inner_smul_right] at hle
    linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hk]
  change ⟪c, ι x⟫ ≤ ⟪c, ι (y + d)⟫
  rw [show ι (y + d) = ι y + ι d from map_add ιHom y d, inner_add_right]
  exact (hmin hy).trans (le_add_of_nonneg_right hcost)

end Optimlib
