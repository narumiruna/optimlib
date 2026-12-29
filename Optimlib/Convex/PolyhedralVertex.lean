/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.LinearAlgebra.Determinant
public import Optimlib.Convex.Polyhedron
public import Optimlib.Problem.IntegerProgram
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vertices of polyhedra

A feasible point is extreme exactly when the equalities and tight inequalities
have trivial common kernel. The active set determines the vertex. In finite
dimension one can select a nonsingular square block from these rows.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology Matrix

namespace Optimlib

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

namespace Mixed

variable {κ τ : Type*} [Fintype κ]
  {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ} {x : X}

/-- A direction in the active kernel preserves feasibility for all sufficiently
small steps of either sign. Only the strictly slack inequalities limit the step. -/
theorem eventually_mem_polyhedron_of_activeKer (hx : x ∈ polyhedron B d A b) {v : X}
    (hA : A v = 0) (hB : ∀ i, B x i = d i → B v i = 0) :
    ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ polyhedron B d A b := by
  have hrows : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, B x i + t * B v i ≤ d i := by
    refine eventually_all.mpr fun i => ?_
    rcases (show B x i ≤ d i from hx.1 i).eq_or_lt with hi | hi
    · exact Eventually.of_forall fun t => by rw [hB i hi, mul_zero, add_zero, hi]
    · have hc : Continuous (fun t : ℝ => B x i + t * B v i) :=
        continuous_const.add (continuous_id.mul continuous_const)
      exact (hc.tendsto 0).eventually_le_const (by simpa using hi)
  filter_upwards [hrows] with t ht
  constructor
  · rw [map_add, map_smul]
    exact ht
  · rw [map_add, map_smul, hA, smul_zero, add_zero, hx.2]

/-- At a feasible point, extremality is equivalent to a trivial common kernel
of the equality rows and the tight inequality rows. -/
theorem mem_extremePoints_iff_activeKer (hx : x ∈ polyhedron B d A b) :
    x ∈ (polyhedron B d A b).extremePoints ℝ ↔
      ∀ v : X, A v = 0 → (∀ i, B x i = d i → B v i = 0) → v = 0 := by
  rw [convex_polyhedron.mem_extremePoints_iff_forall_add_sub]
  constructor
  · intro he v hA hB
    obtain ⟨ε, hε, hstep⟩ := Metric.eventually_nhds_iff.mp
      (eventually_mem_polyhedron_of_activeKer hx hA hB)
    obtain ⟨t, ht, hlt⟩ := exists_between hε
    have hp := hstep (y := t) (by rwa [Real.dist_eq, sub_zero, abs_of_pos ht])
    have hm := hstep (y := -t) (by rwa [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ht])
    rw [neg_smul, ← sub_eq_add_neg] at hm
    exact (smul_eq_zero.mp (he.2 _ hp hm)).resolve_left ht.ne'
  · refine fun hk => ⟨hx, fun v hp hm => hk v ?_ ?_⟩
    · have he := hp.2
      rwa [map_add, hx.2, add_eq_left] at he
    · intro i hi
      have h₁ : B (x + v) i ≤ d i := hp.1 i
      have h₂ : B (x - v) i ≤ d i := hm.1 i
      rw [map_add, PiLp.add_apply, hi, add_le_iff_nonpos_right] at h₁
      rw [map_sub, PiLp.sub_apply, hi, sub_le_self_iff] at h₂
      exact le_antisymm h₁ h₂

/-- There are only finitely many vertices: two vertices with the same tight
inequality rows have a difference in the active kernel. -/
theorem finite_extremePoints (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) :
    ((polyhedron B d A b).extremePoints ℝ).Finite := by
  let tight (y : X) := {i | B y i = d i}
  refine Set.Finite.of_injOn (Set.mapsTo_univ tight _) ?_ Set.finite_univ
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  refine (mem_extremePoints_iff_activeKer hx.1).mp hx (x - y) ?_ ?_
  · rw [map_sub, hx.1.2, hy.1.2, sub_self]
  · intro i hi
    have hj : B y i = d i := (Set.ext_iff.mp hxy i).mp hi
    rw [map_sub, PiLp.sub_apply, hi, hj, sub_self]

end Mixed

/-- Polyhedra in real inner product spaces have finitely many extreme points,
without boundedness or a full-dimensionality assumption. -/
theorem IsPolyhedralSet.finite_extremePoints {P : Set X} (hP : IsPolyhedralSet P) :
    (P.extremePoints ℝ).Finite := by
  obtain ⟨κ, τ, _, _, B, d, A, b, rfl⟩ := isPolyhedralSet_iff_exists_polyhedron.mp hP
  exact Mixed.finite_extremePoints B d A b

/-! ## Choosing a basis of rows -/

variable {n : Type*} [Fintype n]

/-- A family of linear forms with trivial common kernel contains a basis of the
dual. Evaluating the selected rows on any given basis gives an invertible block. -/
theorem exists_nonsingular_block_of_trivial_ker {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [DecidableEq n] (e : Module.Basis n ℝ E) (L : ι → Module.Dual ℝ E)
    (hker : ∀ v, (∀ i, L i v = 0) → v = 0) :
    ∃ r : n → ι, Function.Injective r ∧ (Matrix.of fun i j => L (r i) (e j)).det ≠ 0 := by
  let := Module.Finite.of_basis e
  have hs : ⊤ ≤ Submodule.span ℝ (Set.range L) := by
    apply ge_of_eq
    apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hker v) hv)
    exact ⟨L i, ⟨i, rfl⟩, hi⟩
  let f := Module.Basis.ofSpan hs
  let g := f.reindex (f.indexEquiv e.dualBasis)
  have hg : Set.range g ⊆ Set.range L := by
    rw [show Set.range g = Set.range f from f.range_reindex _]
    exact Module.Basis.ofSpan_subset hs
  choose r hr using fun i => hg (Set.mem_range_self i)
  refine ⟨r, fun i j hij => g.injective ?_, ?_⟩
  · rw [← hr i, ← hr j, hij]
  · have he : (Matrix.of fun i j => L (r i) (e j)) = (e.dualBasis.toMatrix g)ᵀ := by
      ext i j
      rw [Matrix.of_apply, hr, transpose_apply, Module.Basis.toMatrix_apply,
        Module.Basis.dualBasis_repr]
    rw [he, det_transpose, ← Module.Basis.det_apply]
    exact (e.dualBasis.isUnit_det g).ne_zero

/-- Select a nonsingular square block at a vertex in any coordinates. The left
indices are tight inequalities and the right indices are equalities. -/
theorem Mixed.exists_active_block {κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq n]
    {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
    {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ} {x : X}
    (e : Module.Basis n ℝ X) (hx : x ∈ (polyhedron B d A b).extremePoints ℝ) :
    ∃ r : n → ({i // B x i = d i} ⊕ τ), Function.Injective r ∧
      (Matrix.of fun i j => Sum.elim (fun k => B (e j) k.val) (A (e j)).ofLp (r i)).det ≠ 0 := by
  let L : ({i // B x i = d i} ⊕ τ) → Module.Dual ℝ X := Sum.elim
    (fun i => ((EuclideanSpace.proj i.val).comp B).toLinearMap)
    (fun j => ((EuclideanSpace.proj j).comp A).toLinearMap)
  have hker (v : X) (hv : ∀ i, L i v = 0) : v = 0 := by
    apply (mem_extremePoints_iff_activeKer hx.1).mp hx v
    · ext j
      exact hv (.inr j)
    · exact fun i hi => hv (.inl ⟨i, hi⟩)
  obtain ⟨r, hr, hd⟩ := exists_nonsingular_block_of_trivial_ker e L hker
  refine ⟨r, hr, ?_⟩
  convert hd using 2
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply]
  cases r i <;> rfl

/-! ## Coordinate inequalities -/

variable {m : Type*} [Fintype m]

/-- Matrix inequalities in Euclidean coordinates are polyhedral. -/
theorem isPolyhedralSet_mulVec_le (A : Matrix m n ℝ) (b : m → ℝ) :
    IsPolyhedralSet {y : EuclideanSpace ℝ n | A *ᵥ y.ofLp ≤ b} := by
  classical
  exact IsPolyhedralSet.le A.toEuclideanLin.toContinuousLinearMap (WithLp.toLp 2 b)

/-- The active-kernel criterion in coordinates, with unrestricted variables. -/
theorem mem_extremePoints_iff_mulVec_activeKer {A : Matrix m n ℝ} {b : m → ℝ}
    {x : EuclideanSpace ℝ n} (hx : A *ᵥ x.ofLp ≤ b) :
    x ∈ ({y : EuclideanSpace ℝ n | A *ᵥ y.ofLp ≤ b}).extremePoints ℝ ↔
      ∀ v : n → ℝ, (∀ i, (A *ᵥ x.ofLp) i = b i → (A *ᵥ v) i = 0) → v = 0 := by
  classical
  let B := A.toEuclideanLin.toContinuousLinearMap
  let Z : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ Empty := 0
  have h : {y : EuclideanSpace ℝ n | A *ᵥ y.ofLp ≤ b} =
      Mixed.polyhedron B (WithLp.toLp 2 b) Z 0 := by
    ext y
    exact ⟨fun hy => ⟨hy, rfl⟩, fun hy => hy.1⟩
  have hx' : x ∈ Mixed.polyhedron B (WithLp.toLp 2 b) Z 0 := ⟨hx, rfl⟩
  rw [h, Mixed.mem_extremePoints_iff_activeKer hx']
  constructor
  · intro hk v hv
    exact (WithLp.toLp_injective 2) (hk (WithLp.toLp 2 v) rfl hv)
  · intro hk v _ hv
    exact (WithLp.ofLp_injective 2) (hk v.ofLp hv)

/-- A vertex of a finite real inequality system solves a nonsingular subsystem
of tight rows, including the empty block in dimension zero. -/
theorem exists_active_submatrix_real [DecidableEq n] {A : Matrix m n ℝ} {b : m → ℝ}
    {x : EuclideanSpace ℝ n}
    (hx : x ∈ ({y : EuclideanSpace ℝ n | A *ᵥ y.ofLp ≤ b}).extremePoints ℝ) :
    ∃ r : n → m, Function.Injective r ∧ (A.submatrix r id).det ≠ 0 ∧
      A.submatrix r id *ᵥ x.ofLp = b ∘ r := by
  let I := {i // (A *ᵥ x.ofLp) i = b i}
  let L : I → Module.Dual ℝ (n → ℝ) := fun i => LinearMap.proj i.val ∘ₗ A.mulVecLin
  have hker (v : n → ℝ) (hv : ∀ i, L i v = 0) : v = 0 :=
    (mem_extremePoints_iff_mulVec_activeKer hx.1).mp hx v (fun i hi => hv ⟨i, hi⟩)
  obtain ⟨r, hr, hd⟩ := exists_nonsingular_block_of_trivial_ker (Pi.basisFun ℝ n) L hker
  refine ⟨Subtype.val ∘ r, Subtype.val_injective.comp hr, ?_, funext fun i => (r i).property⟩
  convert hd using 2
  ext i j
  simp [L, Pi.basisFun_apply]

/-- For integer data, nonsingularity holds over the integers and the selected
right-hand side is integral. Nonnegativity can be encoded by appending `-I`. -/
theorem exists_active_submatrix [DecidableEq n] {A : Matrix m n ℤ} {b : m → ℤ}
    {x : EuclideanSpace ℝ n}
    (hx : x ∈ ({y : EuclideanSpace ℝ n |
      A.map (Int.castRingHom ℝ) *ᵥ y.ofLp ≤ integerPoint b}).extremePoints ℝ) :
    ∃ r : n → m, Function.Injective r ∧ (A.submatrix r id).det ≠ 0 ∧
      (A.submatrix r id).map (Int.castRingHom ℝ) *ᵥ x.ofLp = integerPoint (b ∘ r) := by
  obtain ⟨r, hr, hd, he⟩ := exists_active_submatrix_real hx
  refine ⟨r, hr, fun hzero => hd ?_, he⟩
  exact ((Int.castRingHom ℝ).map_det (A.submatrix r id)).symm.trans (by rw [hzero, map_zero])

end Optimlib
