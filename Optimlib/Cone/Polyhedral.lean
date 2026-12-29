/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Geometry.Convex.Cone.DualFinite
public import Optimlib.Cone.Farkas
public import Optimlib.Problem.IntegralPolyhedron

/-!
# Finite generators of polyhedral cones

Cutting a conical hull by a homogeneous half-space adds generators on its boundary.
The construction works over a real module and preserves integer coordinates for integer rows.
In a finite-dimensional real inner product space, duality gives the converse.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Optimlib

section Halfspaces

variable {E ι : Type*} [AddCommGroup E] [Module ℝ E]

/-- The only combination of strictly negative generators on the boundary is zero. -/
private theorem eq_zero_or_neg_of_mem_hull (a : E →ₗ[ℝ] ℝ) {s : Set E}
    (hs : ∀ x ∈ s, a x < 0) {x : E} (hx : x ∈ PointedCone.hull ℝ s) :
    x = 0 ∨ a x < 0 := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Or.inr (hs x h)
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · exact Or.inr (by rwa [add_zero])
    · exact Or.inr (by rw [map_add]; exact add_neg hx hy)
  | smul t x _ hx =>
    rw [← Nonneg.coe_smul]
    rcases eq_or_lt_of_le t.val_nonneg with ht | ht
    · exact Or.inl (by rw [← ht, zero_smul])
    rcases hx with rfl | hx
    · exact Or.inl (smul_zero _)
    · exact Or.inr (by rw [map_smul]; exact mul_neg_of_pos_of_neg ht hx)

/-- Bilinearity distributes the balancing operation over both conical combinations. -/
private theorem balance_mem (a : E →ₗ[ℝ] ℝ) {P N : Set E} {C : PointedCone ℝ E}
    (h : ∀ u ∈ P, ∀ v ∈ N, a u • v - a v • u ∈ C)
    {p n : E} (hp : p ∈ PointedCone.hull ℝ P) (hn : n ∈ PointedCone.hull ℝ N) :
    a p • n - a n • p ∈ C := by
  suffices PointedCone.hull ℝ P ≤ C.comap (a.smulRight n - a n • LinearMap.id) from this hp
  apply Submodule.span_le.mpr
  intro u hu
  suffices PointedCone.hull ℝ N ≤ C.comap (a u • LinearMap.id - a.smulRight u) from this hn
  exact Submodule.span_le.mpr fun v hv => h u hu v hv

/-- Keep nonnegative generators and balance each pair on opposite sides of the boundary. -/
theorem hull_inter_halfspace (s : Set E) (a : E →ₗ[ℝ] ℝ) :
    (PointedCone.hull ℝ s : Set E) ∩ {x | 0 ≤ a x} =
      (PointedCone.hull ℝ ({u ∈ s | 0 ≤ a u} ∪
        Set.image2 (fun u v => a u • v - a v • u) {u ∈ s | 0 < a u} {v ∈ s | a v < 0}) : Set E) := by
  let P := {u ∈ s | 0 ≤ a u}
  let N := {v ∈ s | a v < 0}
  let C := PointedCone.hull ℝ (P ∪ Set.image2 (fun u v => a u • v - a v • u)
    {u ∈ s | 0 < a u} N)
  apply Set.Subset.antisymm
  · rintro x ⟨hx, ha⟩
    have hs : s = P ∪ N := by
      ext u
      exact ⟨fun hu => (le_or_gt 0 (a u)).imp (And.intro hu) (And.intro hu),
        fun h => h.elim And.left And.left⟩
    rw [hs, SetLike.mem_coe, PointedCone.hull, Submodule.span_union, Submodule.mem_sup] at hx
    obtain ⟨p, hp, n, hn, rfl⟩ := hx
    have hpC : p ∈ C := Submodule.span_mono Set.subset_union_left hp
    rcases eq_zero_or_neg_of_mem_hull a (s := N) (fun _ h => h.2) hn with rfl | hneg
    · rwa [add_zero]
    change 0 ≤ a (p + n) at ha
    have hpos : 0 < a p := ha.trans_lt (by rw [map_add]; exact add_lt_of_neg_right _ hneg)
    -- Scaling by the total positive contribution avoids division by individual row values.
    apply (PointedCone.smul_mem_iff C hpos).mp
    have heq : a p • (p + n) = a (p + n) • p + (a p • n - a n • p) := by
      rw [map_add, add_smul, smul_add]
      abel
    rw [heq]
    refine C.add_mem (PointedCone.smul_mem C ha hpC) (balance_mem a ?_ hp hn)
    intro u hu v hv
    rcases eq_or_lt_of_le hu.2 with hzero | hpos
    · rw [← hzero, zero_smul, zero_sub, ← neg_smul]
      exact PointedCone.smul_mem C (neg_nonneg.mpr hv.2.le) (PointedCone.subset_hull (.inl hu))
    · exact PointedCone.subset_hull (.inr (Set.mem_image2_of_mem ⟨hu.1, hpos⟩ hv))
  · change C ≤ PointedCone.hull ℝ s ⊓ (PointedCone.nonneg ℝ ℝ).comap a
    apply Submodule.span_le.mpr
    rintro _ (⟨hu, ha⟩ | ⟨u, ⟨hu, hpos⟩, v, ⟨hv, hneg⟩, rfl⟩)
    · exact ⟨PointedCone.subset_hull hu, ha⟩
    constructor
    · change a u • v - a v • u ∈ PointedCone.hull ℝ s
      rw [sub_eq_add_neg, ← neg_smul]
      exact Submodule.add_mem _
        (PointedCone.smul_mem _ hpos.le (PointedCone.subset_hull hv))
        (PointedCone.smul_mem _ (neg_nonneg.mpr hneg.le) (PointedCone.subset_hull hu))
    · change 0 ≤ a (a u • v - a v • u)
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- A finite list of cuts preserves finite generation. The new generators stay in any
set `D` preserved by the balancing operation, for instance the integer points. -/
theorem exists_finite_hull_inter_halfspaces [Finite ι] {s D : Set E} (hs : s.Finite)
    (hsD : s ⊆ D) (a : ι → E →ₗ[ℝ] ℝ)
    (hD : ∀ i, ∀ u ∈ D, ∀ v ∈ D, a i u • v - a i v • u ∈ D) :
    ∃ R : Set E, R.Finite ∧ R ⊆ D ∧ (PointedCone.hull ℝ s : Set E) ∩ {x | ∀ i, 0 ≤ a i x} =
      (PointedCone.hull ℝ R : Set E) := by
  suffices ∀ t : Set ι, t.Finite → ∃ R : Set E, R.Finite ∧ R ⊆ D ∧
      (PointedCone.hull ℝ s : Set E) ∩ {x | ∀ i ∈ t, 0 ≤ a i x} =
        (PointedCone.hull ℝ R : Set E) by
    simpa using this Set.univ Set.finite_univ
  intro t ht
  induction t, ht using Set.Finite.induction_on with
  | empty => exact ⟨s, hs, hsD, by simp⟩
  | @insert i t _ _ ih =>
    obtain ⟨R, hR, hRD, heq⟩ := ih
    have hcut : {x | ∀ j ∈ insert i t, 0 ≤ a j x} =
        {x | ∀ j ∈ t, 0 ≤ a j x} ∩ {x | 0 ≤ a i x} := by
      ext x
      simp [and_comm]
    rw [hcut, ← Set.inter_assoc, heq, hull_inter_halfspace]
    refine ⟨_, (hR.sep _).union (Set.Finite.image2 _ (hR.sep _) (hR.sep _)), ?_, rfl⟩
    rintro _ (⟨hu, _⟩ | ⟨u, hu, v, hv, rfl⟩)
    · exact hRD hu
    · exact hD i u (hRD hu.1) v (hRD hv.1)

/-- Opposite generators turn a positive hull into the full linear span. -/
theorem hull_signed_eq_span (s : Set E) :
    (PointedCone.hull ℝ (-s ∪ s) : Set E) = (Submodule.span ℝ s : Set E) := by
  rw [PointedCone.hull, Submodule.span_union, ← PointedCone.span_eq_hull_neg_sup_hull]
  rfl

variable [FiniteDimensional ℝ E]

/-- Every finite homogeneous system on a finite-dimensional real vector space has a
finite generating set. No topology or inner product is required. -/
theorem exists_finite_hull_halfspaces [Finite ι] (a : ι → E →ₗ[ℝ] ℝ) :
    ∃ R : Set E, R.Finite ∧ {x | ∀ i, 0 ≤ a i x} = (PointedCone.hull ℝ R : Set E) := by
  have hf := Set.finite_range (Module.finBasis ℝ E)
  obtain ⟨R, hR, _, heq⟩ := exists_finite_hull_inter_halfspaces (hf.neg.union hf)
    (Set.subset_univ _) a (fun _ _ _ _ _ => Set.mem_univ _)
  rw [hull_signed_eq_span, Module.Basis.span_eq] at heq
  exact ⟨R, hR, by simpa using heq⟩

/-- The cone of vectors nonnegative on a finite set is finitely generated, for any pairing. -/
theorem fg_of_dualFG {M : Type*} [AddCommGroup M] [Module ℝ M]
    {p : M →ₗ[ℝ] E →ₗ[ℝ] ℝ} {C : PointedCone ℝ E} (hC : C.DualFG p) : C.FG := by
  obtain ⟨s, rfl⟩ := hC
  obtain ⟨R, hR, heq⟩ := exists_finite_hull_halfspaces (fun i : s => p i)
  refine Submodule.fg_def.mpr ⟨R, hR, SetLike.coe_injective ?_⟩
  rw [← heq]
  ext x
  simp

end Halfspaces

/-- In a finite-dimensional real inner product space, a cone has finitely many generators
if and only if it is the positive dual of a finite set. -/
theorem fg_iff_dualFG {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (C : PointedCone ℝ H) : C.FG ↔ C.DualFG (innerₗ H) := by
  refine ⟨fun hC => ?_, fg_of_dualFG⟩
  let := FiniteDimensional.completeSpace ℝ H
  let K : ProperCone ℝ H := ⟨C, isClosed_of_fg_pointedCone hC⟩
  refine PointedCone.DualFG.iff_exists_fg_dual.mpr ⟨PointedCone.dual (innerₗ H) C,
    fg_of_dualFG (PointedCone.DualFG.dual_of_fg _ hC), ?_⟩
  exact congrArg ClosedSubmodule.toSubmodule (ProperCone.innerDual_innerDual K)

section Integer

open Matrix IntegerPolyhedron

variable {m n : Type*} [Finite m]

/-- Cutting an integer-generated cone by rows taking integer values on integer points
still gives a cone generated by finitely many integer vectors. -/
theorem exists_integer_generators_inter_halfspaces {s : Set (EuclideanSpace ℝ n)}
    (hs : s.Finite) (hsZ : s ⊆ Set.range ι) (a : m → EuclideanSpace ℝ n →ₗ[ℝ] ℝ)
    (ha : ∀ i z, ∃ k : ℤ, a i (ι z) = k) :
    ∃ R : Set (n → ℤ), R.Finite ∧
      (PointedCone.hull ℝ s : Set (EuclideanSpace ℝ n)) ∩ {x | ∀ i, 0 ≤ a i x} =
        (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ n)) := by
  have hD : ∀ i, ∀ u ∈ Set.range ι, ∀ v ∈ Set.range ι, a i u • v - a i v • u ∈ Set.range ι := by
    rintro i _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    obtain ⟨k, hk⟩ := ha i u
    obtain ⟨l, hl⟩ := ha i v
    refine ⟨fun j => k * v j - l * u j, ?_⟩
    ext j
    simp [hk, hl]
  obtain ⟨T, hT, hTZ, h⟩ := exists_finite_hull_inter_halfspaces hs hsZ a hD
  rw [← Set.image_univ] at hTZ
  obtain ⟨R, _, hR, rfl⟩ := hT.exists_subset_finite_image_eq hTZ
  exact ⟨R, hR, h⟩

variable [Fintype n]

/-- Homogeneous integer inequalities have a finite set of signed integer generators.
The variables need not be nonnegative and the cone may contain lines. -/
theorem exists_integer_generators_mulVec_le (A : Matrix m n ℤ) :
    ∃ R : Set (n → ℤ), R.Finite ∧
      {x : EuclideanSpace ℝ n | A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ 0} =
        (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ n)) := by
  classical
  let e := EuclideanSpace.basisFun n ℝ
  have hs := Set.finite_range e
  have hsZ : -Set.range e ∪ Set.range e ⊆ Set.range ι := by
    rw [Set.neg_range]
    apply Set.union_subset
    · refine Set.range_subset_iff.mpr fun i => ⟨-Pi.single i 1, ?_⟩
      ext j
      simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
    · refine Set.range_subset_iff.mpr fun i => ⟨Pi.single i 1, ?_⟩
      ext j
      simp [e, EuclideanSpace.basisFun_apply, PiLp.single_apply, Pi.single_apply]
  let a := fun i : m => -((EuclideanSpace.proj i).toLinearMap.comp
    (A.map (Int.castRingHom ℝ)).toEuclideanLin)
  have ha : ∀ i z, ∃ k : ℤ, a i (ι z) = k := by
    intro i z
    refine ⟨-((A *ᵥ z) i), ?_⟩
    rw [Int.cast_neg]
    exact congrArg Neg.neg ((Int.castRingHom ℝ).map_mulVec A z i).symm
  obtain ⟨R, hR, heq⟩ := exists_integer_generators_inter_halfspaces (hs.neg.union hs) hsZ a ha
  have hspan : Submodule.span ℝ (Set.range e) = ⊤ := by
    simpa only [OrthonormalBasis.coe_toBasis] using e.toBasis.span_eq
  rw [hull_signed_eq_span, hspan] at heq
  refine ⟨R, hR, ?_⟩
  rw [← heq]
  ext x
  change (∀ i, (A.map (Int.castRingHom ℝ) *ᵥ x.ofLp) i ≤ 0) ↔
    x ∈ (⊤ : Submodule ℝ _) ∧ ∀ i, 0 ≤ -(A.map (Int.castRingHom ℝ) *ᵥ x.ofLp) i
  simp

/-- Integer directions for the homogeneous system with coordinate lower bounds. -/
theorem exists_integer_generators_nonneg_mulVec_le (A : Matrix m n ℤ) :
    ∃ R : Set (n → ℤ), R.Finite ∧
      {x : EuclideanSpace ℝ n | 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ 0} =
        (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ n)) := by
  classical
  have h := P_eq_mulVec_le A 0
  rw [P, show integerPoint (0 : m → ℤ) = 0 by ext; simp [integerPoint],
    show integerPoint (Sum.elim (0 : m → ℤ) (0 : n → ℤ)) = 0 by
      ext (i | j) <;> simp [integerPoint]] at h
  rw [h]
  exact exists_integer_generators_mulVec_le _

/-- Clearing each row's denominators by a positive factor preserves its half-space.
Thus a rational homogeneous system also has integer direction generators. -/
theorem exists_integer_generators_rat_mulVec_le (A : Matrix m n ℚ) :
    ∃ R : Set (n → ℤ), R.Finite ∧
      {x : EuclideanSpace ℝ n | A.map (Rat.castHom ℝ) *ᵥ x.ofLp ≤ 0} =
        (PointedCone.hull ℝ (ι '' R) : Set (EuclideanSpace ℝ n)) := by
  let d (i : m) := ∏ j, (A i j).den
  have hd (i : m) : 0 < (d i : ℝ) :=
    Nat.cast_pos.mpr (Finset.prod_pos fun _ _ => Rat.den_pos _)
  have hrow (i : m) (j : n) : ∃ b : ℤ, (b : ℝ) = (d i : ℝ) * A i j := by
    obtain ⟨k, hk⟩ : (A i j).den ∣ d i :=
      Finset.dvd_prod_of_mem (fun j => (A i j).den) (Finset.mem_univ _)
    refine ⟨k * (A i j).num, ?_⟩
    rw [Int.cast_mul, Int.cast_natCast, hk, Nat.cast_mul, mul_comm _ (k : ℝ), mul_assoc]
    congr 1
    simpa only [Rat.cast_intCast, Rat.cast_natCast, Rat.cast_mul] using
      congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num (A i j)).symm
  choose b hb using hrow
  obtain ⟨R, hR, heq⟩ := exists_integer_generators_mulVec_le (of b)
  refine ⟨R, hR, ?_⟩
  rw [← heq]
  ext x
  apply forall_congr'
  intro i
  change (∑ j, (A i j : ℝ) * x j) ≤ 0 ↔ (∑ j, (b i j : ℝ) * x j) ≤ 0
  rw [← mul_le_mul_iff_right₀ (hd i), mul_zero]
  simp only [Finset.mul_sum, hb, mul_assoc]

end Integer

end Optimlib
