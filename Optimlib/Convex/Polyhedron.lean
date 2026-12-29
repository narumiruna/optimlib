/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Recession
public import Optimlib.Duality.AffineBound

/-!
# Finite systems of half-spaces

The half-space description works with the ordinary product norm. On inner product
spaces it describes exactly the mixed systems of affine inequalities and equalities.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A polyhedral set is an intersection of finitely many closed linear half-spaces.
An empty family of inequalities describes the whole space. -/
def IsPolyhedralSet (C : Set E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ),
    C = {x | ∀ i, a i x ≤ b i}

namespace IsPolyhedralSet

variable {C D : Set E}

/-- The index set of the rows can be finite in any universe. -/
theorem of_forall {ι : Type*} [Finite ι] (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    IsPolyhedralSet {x | ∀ i, a i x ≤ b i} := by
  let := Fintype.ofFinite ι
  let e := (Fintype.equivFin ι).symm
  exact ⟨Fin (Fintype.card ι), inferInstance, a ∘ e, b ∘ e,
    Set.ext fun x => e.surjective.forall (p := fun i => a i x ≤ b i)⟩

/-- A single weak inequality is polyhedral. -/
theorem halfSpace (a : E →L[ℝ] ℝ) (b : ℝ) : IsPolyhedralSet {x | a x ≤ b} := by
  simpa using of_forall (fun _ : Unit => a) (fun _ => b)

/-- Every polyhedral set is closed, including inconsistent systems. -/
theorem isClosed (hC : IsPolyhedralSet C) : IsClosed C := by
  obtain ⟨ι, _, a, b, rfl⟩ := hC
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (a i).continuous continuous_const

/-- Every polyhedral set is convex. -/
theorem convex (hC : IsPolyhedralSet C) : Convex ℝ C := by
  obtain ⟨ι, _, a, b, rfl⟩ := hC
  rw [Set.ofPred_forall]
  exact convex_iInter fun i => (convex_Iic (b i)).linear_preimage (a i).toLinearMap

/-- Intersect two systems by collecting their rows. -/
theorem inter (hC : IsPolyhedralSet C) (hD : IsPolyhedralSet D) :
    IsPolyhedralSet (C ∩ D) := by
  obtain ⟨ι, _, a, b, rfl⟩ := hC
  obtain ⟨κ, _, c, d, rfl⟩ := hD
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d, ?_⟩
  ext x
  simp [Sum.forall]

/-- Finite intersections of polyhedral sets are polyhedral. -/
theorem iInter {ι : Type*} [Finite ι] {S : ι → Set E} (h : ∀ i, IsPolyhedralSet (S i)) :
    IsPolyhedralSet (⋂ i, S i) := by
  choose κ hκ a b he using h
  have hs : (⋂ i, S i) = {x | ∀ j : Σ i, κ i, a j.1 j.2 x ≤ b j.1 j.2} := by
    ext x
    simp [he, Sigma.forall]
  rw [hs]
  exact of_forall (fun j : Σ i, κ i => a j.1 j.2) (fun j => b j.1 j.2)

/-- Pull back each row along a continuous linear map. -/
theorem preimage (hC : IsPolyhedralSet C) (L : F →L[ℝ] E) :
    IsPolyhedralSet (L ⁻¹' C) := by
  obtain ⟨ι, hι, a, b, rfl⟩ := hC
  exact ⟨ι, hι, fun i => (a i).comp L, b, rfl⟩

/-- Polyhedral sets are closed under Cartesian products with the ordinary product norm. -/
theorem prod {S : Set F} (hC : IsPolyhedralSet C) (hS : IsPolyhedralSet S) :
    IsPolyhedralSet (C ×ˢ S) :=
  (hC.preimage (ContinuousLinearMap.fst ℝ E F)).inter
    (hS.preimage (ContinuousLinearMap.snd ℝ E F))

/-- Componentwise inequalities in Euclidean space give finitely many scalar rows. -/
theorem le {ι : Type*} [Fintype ι] (B : E →L[ℝ] EuclideanSpace ℝ ι)
    (d : EuclideanSpace ℝ ι) : IsPolyhedralSet {x | B x ≤ d} :=
  of_forall (fun i => (EuclideanSpace.proj i).comp B) d.ofLp

/-- Pack all inequalities into one map with a Euclidean codomain. -/
theorem exists_le (hC : IsPolyhedralSet C) :
    ∃ (ι : Type) (_ : Fintype ι) (B : E →L[ℝ] EuclideanSpace ℝ ι)
      (d : EuclideanSpace ℝ ι), C = {x | B x ≤ d} := by
  obtain ⟨ι, hι, a, b, rfl⟩ := hC
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  exact ⟨ι, hι, e.toContinuousLinearMap.comp (ContinuousLinearMap.pi a), WithLp.toLp 2 b, rfl⟩

/-- A vector equality is a pair of opposite inequalities in each coordinate. -/
theorem eq [FiniteDimensional ℝ F] (A : E →L[ℝ] F) (b : F) :
    IsPolyhedralSet {x | A x = b} := by
  let e := (Module.finBasis ℝ F).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ => ℝ)).symm
  let B := e.toContinuousLinearMap.comp A
  have hs : {x | A x = b} = {x | B x ≤ e b} ∩ {x | (-B) x ≤ -e b} := by
    ext x
    change A x = b ↔ e (A x) ≤ e b ∧ -e (A x) ≤ -e b
    rw [neg_le_neg_iff, ← le_antisymm_iff, e.injective.eq_iff]
  rw [hs]
  exact (le B (e b)).inter (le (-B) (-e b))

end IsPolyhedralSet

variable {H κ τ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Splitting every equality into two opposite rows gives a system of inequalities. -/
theorem Mixed.mem_polyhedron_iff_le {B : H →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
    {A : H →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ} {x : H} :
    x ∈ polyhedron B d A b ↔ B x ≤ d ∧ A x ≤ b ∧ -(A x) ≤ -b := by
  change B x ≤ d ∧ A x = b ↔ B x ≤ d ∧ A x ≤ b ∧ -(A x) ≤ -b
  rw [neg_le_neg_iff, ← le_antisymm_iff]

/-- Every mixed system with finitely many rows is polyhedral. -/
theorem Mixed.isPolyhedralSet_polyhedron [Fintype κ] [Fintype τ]
    (B : H →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : H →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) :
    IsPolyhedralSet (polyhedron B d A b) := by
  have hs : polyhedron B d A b = {x | B x ≤ d} ∩ ({x | A x ≤ b} ∩ {x | (-A) x ≤ -b}) :=
    Set.ext fun _ => mem_polyhedron_iff_le
  rw [hs]
  exact (IsPolyhedralSet.le B d).inter ((IsPolyhedralSet.le A b).inter
    (IsPolyhedralSet.le (-A) (-b)))

/-- Mixed systems and half-space descriptions define the same sets in inner product spaces. -/
theorem isPolyhedralSet_iff_exists_polyhedron {C : Set H} :
    IsPolyhedralSet C ↔ ∃ (κ τ : Type) (_ : Fintype κ) (_ : Fintype τ)
      (B : H →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
      (A : H →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ),
      C = Mixed.polyhedron B d A b := by
  constructor
  · intro hC
    obtain ⟨ι, hι, B, d, rfl⟩ := hC.exists_le
    refine ⟨ι, Empty, hι, inferInstance, B, d, 0, 0, ?_⟩
    ext x
    simp [Mixed.polyhedron]
  · rintro ⟨ι, σ, _, _, B, d, A, b, rfl⟩
    exact Mixed.isPolyhedralSet_polyhedron B d A b

/-- A nonempty mixed system has the corresponding homogeneous recession cone.
Nonemptiness supplies a starting point for testing each row along an arbitrarily long ray. -/
theorem Mixed.recessionCone_polyhedron {B : H →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
    {A : H →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}
    (hne : (polyhedron B d A b).Nonempty) :
    recessionCone (polyhedron B d A b) = polyhedron B 0 A 0 := by
  ext v
  constructor
  · intro hv
    obtain ⟨x, hx⟩ := hne
    constructor
    · intro i
      change B v i ≤ 0
      by_contra! hpos
      let t : ℝ := (d i - B x i + 1) / B v i
      have ht : 0 ≤ t := div_nonneg (add_nonneg (sub_nonneg.mpr (hx.1 i)) zero_le_one) hpos.le
      have hi := (hv x hx t ht).1
      rw [map_add, map_smul] at hi
      have h : B x i + t * B v i ≤ d i := hi i
      rw [show t * B v i = d i - B x i + 1 from div_mul_cancel₀ _ hpos.ne',
        ← add_assoc, add_sub_cancel] at h
      exact (lt_add_one _).not_ge h
    · have he := (hv x hx 1 zero_le_one).2
      rw [one_smul, map_add, hx.2] at he
      exact add_left_cancel (he.trans (add_zero b).symm)
  · intro hv x hx t ht
    constructor
    · rw [map_add, map_smul]
      exact fun i => (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos ht (hv.1 i))).trans (hx.1 i)
    · rw [map_add, map_smul, hv.2, smul_zero, add_zero, hx.2]

end Optimlib
