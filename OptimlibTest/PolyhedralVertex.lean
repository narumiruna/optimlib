/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Active rows at polyhedral vertices

Duplicate equality rows do not remove a vertex. A point inside an edge has a
nonzero two-sided direction, even though one of its inequalities is tight.
-/

set_option autoImplicit false

open Matrix

namespace Optimlib.Examples.PolyhedralVertex

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "negId" => (-ContinuousLinearMap.id ℝ Plane)

/-- Two copies of the same equality row. -/
noncomputable def sumTwice : Plane →L[ℝ] Plane :=
  ((EuclideanSpace.proj 0 + EuclideanSpace.proj 1) : Plane →L[ℝ] ℝ).smulRight
    (WithLp.toLp 2 fun _ => 1)

local notation "edge" => Mixed.polyhedron negId 0 sumTwice !₂[1, 1]

/-- At `(1,0)`, the tight lower bound on the second coordinate and either
copy of `x₁+x₂=1` determine the point. -/
theorem repeated_equalities_vertex :
    ((edge).extremePoints ℝ).Finite ∧ (!₂[1, 0] : Plane) ∈ (edge).extremePoints ℝ := by
  have hx : (!₂[1, 0] : Plane) ∈ edge := by
    constructor
    · intro i
      fin_cases i <;> norm_num
    · ext i
      fin_cases i <;> simp [sumTwice]
  refine ⟨Mixed.finite_extremePoints _ _ _ _, (Mixed.mem_extremePoints_iff_activeKer hx).mpr ?_⟩
  intro v hA hB
  have h₁ : v 1 = 0 := neg_eq_zero.mp (hB 1 (by simp))
  have hsum := congrArg (fun w : Plane => w 0) hA
  simp [sumTwice, h₁] at hsum
  exact PiLp.ext (by simp [Fin.forall_fin_two, hsum, h₁])

/-- A nonsingular selection cannot use just the duplicate equality rows. -/
theorem repeated_equalities_block :
    let e := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    let x : Plane := !₂[1, 0]
    ∃ r : Fin 2 → ({i // negId x i = (0 : Plane) i} ⊕ Fin 2), Function.Injective r ∧
      (Matrix.of fun i j => Sum.elim (fun k => negId (e j) k.val)
        (sumTwice (e j)).ofLp (r i)).det ≠ 0 ∧ ∃ i, (r i).isLeft := by
  intro e x
  obtain ⟨r, hr, hd⟩ := Mixed.exists_active_block e repeated_equalities_vertex.2
  refine ⟨r, hr, hd, ?_⟩
  rcases h₀ : r 0 with a | a
  · exact ⟨0, by rw [h₀]; rfl⟩
  rcases h₁ : r 1 with b | b
  · exact ⟨1, by rw [h₁]; rfl⟩
  exfalso
  apply hd
  apply det_zero_of_row_eq (show (0 : Fin 2) ≠ 1 by decide)
  funext j
  simp [h₀, h₁, sumTwice]

/-- With no coordinates or rows, the feasible set is a singleton and its
unique point passes the kernel test. -/
theorem zero_dimensional_singleton :
    let Z : EuclideanSpace ℝ Empty →L[ℝ] EuclideanSpace ℝ Empty := 0
    let P := Mixed.polyhedron Z 0 Z 0
    P = {0} ∧ P.extremePoints ℝ = {0} := by
  intro Z P
  have h : 0 ∈ P := ⟨le_rfl, rfl⟩
  have he := (Mixed.mem_extremePoints_iff_activeKer h).mpr
    (fun _ _ _ => Subsingleton.elim _ _)
  exact ⟨Set.eq_singleton_iff_unique_mem.mpr ⟨h, fun _ _ => Subsingleton.elim _ _⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨he, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- The empty integer system selects the empty determinant, not a zero minor. -/
theorem empty_active_block :
    let A : Matrix Empty Empty ℤ := 0
    ∃ r : Empty → Empty, Function.Injective r ∧ (A.submatrix r id).det = 1 := by
  intro A
  have h : A.map (Int.castRingHom ℝ) *ᵥ (0 : EuclideanSpace ℝ Empty).ofLp ≤
      integerPoint (0 : Empty → ℤ) := fun i => nomatch i
  have he := (mem_extremePoints_iff_mulVec_activeKer h).mpr (fun _ _ => Subsingleton.elim _ _)
  obtain ⟨r, hr, _, _⟩ := exists_active_submatrix he
  exact ⟨r, hr, det_isEmpty⟩

/-- The augmented system `[1 1; -I]` describes a triangle. -/
def triangleRows : Matrix (Fin 1 ⊕ Fin 2) (Fin 2) ℤ :=
  Matrix.fromRows !![1, 1] (-1)

/-- The lower bounds use zero on both coordinates. -/
def triangleBounds : Fin 1 ⊕ Fin 2 → ℤ := Sum.elim ![1] 0

/-- Evaluate both blocks of the integer matrix after the real cast. -/
theorem triangle_product (v : Fin 2 → ℝ) :
    triangleRows.map (Int.cast : ℤ → ℝ) *ᵥ v = Sum.elim ![v 0 + v 1] (-v) := by
  funext i
  rcases i with i | i <;> fin_cases i <;>
    simp [triangleRows, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]

/-- The vertex `(1,0)` solves a nonsingular subsystem of the augmented matrix. -/
theorem triangle_vertex :
    let x : Plane := !₂[1, 0]
    let P := {y : Plane | triangleRows.map (Int.castRingHom ℝ) *ᵥ y.ofLp ≤
      integerPoint triangleBounds}
    (P.extremePoints ℝ).Finite ∧ x ∈ P.extremePoints ℝ ∧
      ∃ r : Fin 2 → Fin 1 ⊕ Fin 2, Function.Injective r ∧
        (triangleRows.submatrix r id).det ≠ 0 ∧
        (triangleRows.submatrix r id).map (Int.castRingHom ℝ) *ᵥ x.ofLp =
          integerPoint (triangleBounds ∘ r) := by
  intro x P
  have h : triangleRows.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint triangleBounds := by
    norm_num [triangle_product, Pi.le_def, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      integerPoint, triangleBounds, x]
  have he : x ∈ P.extremePoints ℝ := by
    apply (mem_extremePoints_iff_mulVec_activeKer h).mpr
    intro v hv
    norm_num [triangle_product, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      integerPoint, triangleBounds, x] at hv
    have hv₀ : v 0 = 0 := by simpa [hv.2] using hv.1
    exact funext (by simp [Fin.forall_fin_two, hv₀, hv.2])
  exact ⟨(isPolyhedralSet_mulVec_le _ _).finite_extremePoints, he, exists_active_submatrix he⟩

/-- The midpoint of the sloping edge is feasible and tight, but `(1,-1)`
remains in the active kernel, so it is not a vertex. -/
theorem edge_midpoint_not_vertex :
    let x : Plane := !₂[1 / 2, 1 / 2]
    let A := triangleRows.map (Int.castRingHom ℝ)
    let b := integerPoint triangleBounds
    A *ᵥ x.ofLp ≤ b ∧ (A *ᵥ x.ofLp) (.inl 0) = b (.inl 0) ∧
      x ∉ ({y : Plane | A *ᵥ y.ofLp ≤ b}).extremePoints ℝ := by
  intro x A b
  have h : A *ᵥ x.ofLp ≤ b := by
    norm_num [A, b, triangle_product, Pi.le_def, Sum.forall, Fin.forall_fin_one,
      Fin.forall_fin_two, integerPoint, triangleBounds, x]
  refine ⟨h, by norm_num [A, b, triangle_product, x, integerPoint, triangleBounds], ?_⟩
  intro he
  have hv := (mem_extremePoints_iff_mulVec_activeKer h).mp he ![1, -1] (by
    norm_num [A, b, triangle_product, Sum.forall, Fin.forall_fin_one, Fin.forall_fin_two,
      integerPoint, triangleBounds, x])
  exact one_ne_zero (congrFun hv 0)

/-- A tight row alone cannot certify a vertex at an infeasible point.
The point `0` saturates `x ≤ 0` but violates `x ≥ 1`. -/
theorem active_kernel_without_feasibility :
    let B := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, -1] : Plane)
    let d : Plane := !₂[0, -1]
    let A : ℝ →L[ℝ] Plane := 0
    (∀ v : ℝ, A v = 0 → (∀ i, B 0 i = d i → B v i = 0) → v = 0) ∧
      (0 : ℝ) ∉ (Mixed.polyhedron B d A 0).extremePoints ℝ := by
  intro B d A
  constructor
  · intro v _ hv
    simpa [B, ContinuousLinearMap.toSpanSingleton_apply] using hv 0 (by simp [d])
  · intro he
    have h : B 0 1 ≤ d 1 := he.1.1 1
    norm_num [d] at h

end Optimlib.Examples.PolyhedralVertex

#print axioms Optimlib.Mixed.eventually_mem_polyhedron_of_activeKer
#print axioms Optimlib.Mixed.mem_extremePoints_iff_activeKer
#print axioms Optimlib.Mixed.finite_extremePoints
#print axioms Optimlib.IsPolyhedralSet.finite_extremePoints
#print axioms Optimlib.exists_nonsingular_block_of_trivial_ker
#print axioms Optimlib.Mixed.exists_active_block
#print axioms Optimlib.isPolyhedralSet_mulVec_le
#print axioms Optimlib.mem_extremePoints_iff_mulVec_activeKer
#print axioms Optimlib.exists_active_submatrix_real
#print axioms Optimlib.exists_active_submatrix
#print axioms Optimlib.Examples.PolyhedralVertex.sumTwice
#print axioms Optimlib.Examples.PolyhedralVertex.repeated_equalities_vertex
#print axioms Optimlib.Examples.PolyhedralVertex.repeated_equalities_block
#print axioms Optimlib.Examples.PolyhedralVertex.zero_dimensional_singleton
#print axioms Optimlib.Examples.PolyhedralVertex.empty_active_block
#print axioms Optimlib.Examples.PolyhedralVertex.triangleRows
#print axioms Optimlib.Examples.PolyhedralVertex.triangleBounds
#print axioms Optimlib.Examples.PolyhedralVertex.triangle_product
#print axioms Optimlib.Examples.PolyhedralVertex.triangle_vertex
#print axioms Optimlib.Examples.PolyhedralVertex.edge_midpoint_not_vertex
#print axioms Optimlib.Examples.PolyhedralVertex.active_kernel_without_feasibility
