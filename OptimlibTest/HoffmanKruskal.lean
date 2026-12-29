/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Hoffman–Kruskal: integer right-hand sides and nonnegativity

A scalar interval distinguishes one right-hand side from all of them. A half-space
with a line shows why the vertex formulation needs nonnegativity.
-/

set_option autoImplicit false

namespace Optimlib.Examples.HoffmanKruskal

open Matrix IntegerPolyhedron

local notation "Line" => EuclideanSpace ℝ (Fin 1)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Scalar" => Matrix (Fin 1) (Fin 1) ℤ

/-- Apply the converse: every vertex of `0 ≤ x ≤ b` must be one of its endpoints. -/
theorem identity_via_vertices : (1 : Scalar).IsTotallyUnimodular := by
  apply (hoffmanKruskal_extremePoints _).mpr
  intro b x hx
  by_cases h₀ : x 0 = 0
  · exact ⟨0, PiLp.ext (by simp [Fin.forall_fin_one, h₀])⟩
  have hb : x 0 = (b 0 : ℝ) := by
    by_contra h
    have he := (mem_extremePoints_P_iff hx.1).mp hx (fun _ => 1)
      (by simp [Fin.forall_fin_one, integerPoint, mulVec, dotProduct, h])
      (by simp [Fin.forall_fin_one, h₀])
    exact one_ne_zero (congrFun he 0)
  exact ⟨b, PiLp.ext (by simp [Fin.forall_fin_one, hb])⟩

/-- The shifted ray `[1,∞)` is unbounded but is the actual hull of its integer points. -/
theorem unbounded_ray :
    let S := P (-1 : Scalar) ![-1]
    S = {x : Line | 1 ≤ x 0} ∧ ¬ Bornology.IsBounded S ∧ Integral S := by
  intro S
  have hA : (-1 : Scalar).IsTotallyUnimodular :=
    (tu_fromRows_neg identity_via_vertices).submatrix Sum.inr id
  have hr : S = {x : Line | 1 ≤ x 0} := by
    ext x
    change ((∀ i, 0 ≤ x i) ∧ (-1 : Scalar).map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤
      integerPoint ![-1]) ↔ 1 ≤ x 0
    norm_num [Pi.le_def, Fin.forall_fin_one, integerPoint, mulVec, dotProduct]
    exact fun h => zero_le_one.trans h
  refine ⟨hr, ?_, (hoffmanKruskal _).mp hA _⟩
  intro hb
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  let x : Line := !₂[|R| + 1]
  have hx : x ∈ S := by
    rw [hr]
    change 1 ≤ |R| + 1
    exact le_add_of_nonneg_left (abs_nonneg R)
  have h := (PiLp.norm_apply_le x 0).trans (hR x hx)
  change ‖|R| + 1‖ ≤ R at h
  rw [Real.norm_eq_abs] at h
  linarith [le_abs_self R, le_abs_self (|R| + 1)]

/-- The TU system `0 ≤ x ≤ -1` has an empty integer hull and an empty relaxation. -/
theorem empty_domain :
    P (1 : Scalar) ![-1] = ∅ ∧ Integral (P (1 : Scalar) ![-1]) := by
  refine ⟨Set.eq_empty_of_forall_notMem ?_, integral_of_tu identity_via_vertices _⟩
  intro x hx
  have h₀ : 0 ≤ x 0 := hx.1 0
  have h₁ := hx.2 0
  norm_num [integerPoint, mulVec, dotProduct] at h₁
  linarith

/-- An integer coordinate cannot be `1/2`. -/
theorem not_half (z : ℤ) : (z : ℝ) ≠ 1 / 2 := by
  intro h
  have hz : 2 * z = 1 := by exact_mod_cast (show (2 : ℝ) * z = 1 by linarith)
  omega

/-- The right endpoint of `0 ≤ 2x ≤ 1` is a fractional vertex. -/
theorem half_vertex :
    let x : Line := !₂[1 / 2]
    x ∈ (P !![2] ![1]).extremePoints ℝ ∧ x ∉ Set.range ι := by
  intro x
  have hx : x ∈ P !![2] ![1] := by
    constructor
    · intro i
      fin_cases i
      norm_num [x]
    · norm_num [Pi.le_def, Fin.forall_fin_one, x, integerPoint, mulVec, dotProduct]
  refine ⟨(mem_extremePoints_P_iff hx).mpr ?_, ?_⟩
  · intro v hv _
    have h := hv 0 (by norm_num [x, integerPoint, mulVec, dotProduct])
    norm_num [mulVec, dotProduct] at h
    exact funext (by simp [Fin.forall_fin_one, h])
  · rintro ⟨z, hz⟩
    exact not_half (z 0) (congrArg (fun y : Line => y 0) hz)

/-- A single integral interval is not enough: `[2]` works for `b=2`, not `b=1`. -/
theorem one_rhs_not_enough :
    Integral (P !![2] ![2]) ∧ ¬ Integral (P !![2] ![1]) ∧
      ¬ (!![2] : Scalar).IsTotallyUnimodular := by
  have he : P !![2] ![2] = P (1 : Scalar) ![1] := by
    ext x
    rw [mem_P_iff, mem_P_iff]
    norm_num [Pi.le_def, Fin.forall_fin_one, integerPoint, mulVec, dotProduct]
  have hn : ¬ Integral (P !![2] ![1]) := fun h =>
    half_vertex.2 (h.extremePoints_subset half_vertex.1)
  rw [he]
  exact ⟨integral_of_tu identity_via_vertices _, hn, fun h => hn ((hoffmanKruskal _).mp h _)⟩

/-- Even `[1]` fails with a noninteger right-hand side. -/
theorem half_rhs :
    let A := (1 : Scalar)
    A.IsTotallyUnimodular ∧
      ¬ Integral {x : Line | 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ ![1 / 2]} := by
  intro A
  have he : {x : Line | 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ ![1 / 2]} =
      P !![2] ![1] := by
    ext x
    rw [Set.mem_ofPred_eq, mem_P_iff, and_congr_right_iff]
    intro _
    norm_num [A, Pi.le_def, Fin.forall_fin_one, integerPoint, mulVec, dotProduct]
    constructor <;> intro h <;> linarith
  rw [he]
  exact ⟨identity_via_vertices, one_rhs_not_enough.2.1⟩

/-- On the bounded interval `[-1,1]` the vertex test works without nonnegativity.
The interval is integral even though it contains the fractional point `1/2`. -/
theorem signed_interval :
    let M : Matrix (Fin 2) (Fin 1) ℝ := !![1; -1]
    let S := {x : Line | M *ᵥ x.ofLp ≤ ![1, 1]}
    Integral S ∧ (!₂[-1] : Line) ∈ S ∧ (!₂[1 / 2] : Line) ∈ S ∧
      (!₂[1 / 2] : Line) ∉ Set.range ι := by
  intro M S
  have hs (x : Line) : x ∈ S ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := by
    norm_num [S, M, Pi.le_def, Fin.forall_fin_two, mulVec, dotProduct, neg_le, and_comm]
  have hb : Bornology.IsBounded S := by
    have hc : IsCompact (Set.Icc (![-1] : Fin 1 → ℝ) ![1]) := isCompact_Icc
    refine (hc.image (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ))).isBounded.subset ?_
    intro x hx
    refine ⟨x.ofLp, ?_, rfl⟩
    simpa [Pi.le_def, Fin.forall_fin_one] using (hs x).mp hx
  refine ⟨((isPolyhedralSet_mulVec_le M _).integral_iff_extremePoints_subset hb).mpr ?_,
    (hs _).mpr (by norm_num), (hs _).mpr (by norm_num), half_vertex.2⟩
  intro x hx
  by_cases hp : x 0 = 1
  · exact ⟨![1], PiLp.ext (by simp [Fin.forall_fin_one, hp])⟩
  by_cases hm : -x 0 = 1
  · exact ⟨![-1], PiLp.ext (by norm_num [Fin.forall_fin_one]; linarith)⟩
  have he := (mem_extremePoints_iff_mulVec_activeKer hx.1).mp hx ![1] (by
    norm_num [M, Fin.forall_fin_two, mulVec, dotProduct, hp, hm])
  exact (one_ne_zero (congrFun he 0)).elim

/-- Dropping both lower bounds leaves the half-space `2x + 2y ≤ b`. -/
def freeHalfspace (b : Fin 1 → ℤ) : Set Plane :=
  {x | (!![2, 2] : Matrix (Fin 1) (Fin 2) ℤ).map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint b}

/-- `(1,-1)` is always a two-sided direction, even on the boundary. -/
theorem free_no_vertices (b : Fin 1 → ℤ) : (freeHalfspace b).extremePoints ℝ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx => ?_
  have h := (mem_extremePoints_iff_mulVec_activeKer hx.1).mp hx ![1, -1] (by
    norm_num [Fin.forall_fin_one, mulVec, dotProduct, Fin.sum_univ_two])
  exact one_ne_zero (congrFun h 0)

/-- With nonnegative variables, a proper one-column minor gives a fractional
vertex. Without them the all-vertices condition holds vacuously for every `b`. -/
theorem nonnegativity_essential :
    let A : Matrix (Fin 1) (Fin 2) ℤ := !![2, 2]
    (∃ b x, x ∈ (P A b).extremePoints ℝ ∧ x 0 = 1 / 2) ∧ ¬ A.IsTotallyUnimodular ∧
      ∀ b, (freeHalfspace b).extremePoints ℝ ⊆ Set.range ι := by
  intro A
  let c : Fin 1 → Fin 2 := fun _ => 0
  obtain ⟨b, x, hx, he⟩ := exists_extremePoint_of_submatrix (A := A) id
    (Function.injective_of_subsingleton c) (by norm_num [A, c, det_fin_one])
    (u := ![1 / 2]) (by norm_num [Pi.le_def, Fin.forall_fin_one])
    ⟨![1], funext (by norm_num [A, c, Fin.forall_fin_one, integerPoint, mulVec, dotProduct])⟩
  have h₀ : x 0 = 1 / 2 := congrFun he 0
  refine ⟨⟨b, x, hx, h₀⟩, ?_, fun d => by rw [free_no_vertices]; exact Set.empty_subset _⟩
  intro hA
  obtain ⟨z, hz⟩ := (hoffmanKruskal_extremePoints A).mp hA b hx
  exact not_half (z 0) ((congrArg (fun y : Plane => y 0) hz).trans h₀)

/-- At `b=1` every integer point satisfies `x+y ≤ 0`, but `(1/2,0)` does not.
Thus the empty vertex set does not imply integrality of this unbounded polyhedron. -/
theorem free_not_integral : ¬ Integral (freeHalfspace ![1]) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1
  have hs : ι '' Z (freeHalfspace ![1]) ⊆ {x : Plane | L x ≤ 0} := by
    rintro _ ⟨z, hz, rfl⟩
    have h := (mem_Z_iff.mp hz) 0
    norm_num [integerPoint, mulVec, dotProduct, Fin.sum_univ_two] at h
    have hi : 2 * z 0 + 2 * z 1 ≤ 1 := by
      apply (Int.cast_le (R := ℝ)).mp
      push_cast
      exact h
    change (z 0 : ℝ) + z 1 ≤ 0
    exact_mod_cast (show z 0 + z 1 ≤ 0 by omega)
  have hx : (!₂[1 / 2, 0] : Plane) ∈ freeHalfspace ![1] := by
    norm_num [freeHalfspace, integerPoint, Pi.le_def, Fin.forall_fin_one, mulVec, dotProduct,
      Fin.sum_univ_two]
  intro h
  rw [show freeHalfspace ![1] = _ from h] at hx
  have hbad := convexHull_min hs (IsPolyhedralSet.halfSpace L 0).convex hx
  norm_num [L] at hbad

end Optimlib.Examples.HoffmanKruskal

#print axioms Optimlib.IntegerPolyhedron.ι
#print axioms Optimlib.IntegerPolyhedron.Z
#print axioms Optimlib.IntegerPolyhedron.Integral
#print axioms Optimlib.IntegerPolyhedron.ι_apply
#print axioms Optimlib.IntegerPolyhedron.mem_Z_iff
#print axioms Optimlib.IntegerPolyhedron.mem_range_ι_iff
#print axioms Optimlib.IntegerPolyhedron.image_ι_Z
#print axioms Optimlib.IntegerPolyhedron.Integral.extremePoints_subset
#print axioms Optimlib.IntegerPolyhedron.P
#print axioms Optimlib.IntegerPolyhedron.mem_P_iff
#print axioms Optimlib.IntegerPolyhedron.fromRows_mulVec_le_integerPoint_iff
#print axioms Optimlib.IntegerPolyhedron.P_eq_mulVec_le
#print axioms Optimlib.IntegerPolyhedron.isPolyhedralSet_P
#print axioms Optimlib.IsPolyhedralSet.integral_iff_extremePoints_subset
#print axioms Optimlib.IntegerPolyhedron.extremePoints_subset_of_tu
#print axioms Optimlib.IntegerPolyhedron.integral_inter_Icc_of_tu
#print axioms Optimlib.IntegerPolyhedron.integral_of_tu
#print axioms Optimlib.IntegerPolyhedron.mem_extremePoints_P_iff
#print axioms Optimlib.IntegerPolyhedron.exists_extremePoint_of_submatrix
#print axioms Optimlib.hoffmanKruskal_extremePoints
#print axioms Optimlib.hoffmanKruskal
#print axioms Optimlib.Examples.HoffmanKruskal.identity_via_vertices
#print axioms Optimlib.Examples.HoffmanKruskal.unbounded_ray
#print axioms Optimlib.Examples.HoffmanKruskal.empty_domain
#print axioms Optimlib.Examples.HoffmanKruskal.not_half
#print axioms Optimlib.Examples.HoffmanKruskal.half_vertex
#print axioms Optimlib.Examples.HoffmanKruskal.one_rhs_not_enough
#print axioms Optimlib.Examples.HoffmanKruskal.half_rhs
#print axioms Optimlib.Examples.HoffmanKruskal.signed_interval
#print axioms Optimlib.Examples.HoffmanKruskal.freeHalfspace
#print axioms Optimlib.Examples.HoffmanKruskal.free_no_vertices
#print axioms Optimlib.Examples.HoffmanKruskal.nonnegativity_essential
#print axioms Optimlib.Examples.HoffmanKruskal.free_not_integral
