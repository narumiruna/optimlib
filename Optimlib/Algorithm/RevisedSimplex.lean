module

public import Optimlib.Algorithm.Simplex

@[expose] public section
set_option autoImplicit false
open scoped RealInnerProductSpace
namespace Optimlib.LPBasis

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {A : EuclideanSpace ℝ ι →L[ℝ] Y} (B : LPBasis A) {b : Y} {c : EuclideanSpace ℝ ι}
local notation "X" => EuclideanSpace ℝ ι

theorem sensitivity (b : Y) (c : X) (db : Y) (dc : X)
    (hb : 0 ≤ B.solve b + B.solve db) (hc : 0 ≤ B.reducedCost c + B.reducedCost dc) :
    optimalValue (fun x => ⟪c + dc, x⟫) (lpFeasible A (b + db)) =
      ((⟪c, B.solve b⟫ + ⟪B.solve.adjoint c, db⟫ + ⟪dc, B.solve b⟫ + ⟪dc, B.solve db⟫ : ℝ) : EReal) := by
  have hp : 0 ≤ B.solve (b + db) := by rwa [map_add]
  have hd : 0 ≤ B.reducedCost (c + dc) := by
    rw [reducedCost, map_add, map_add, add_sub_add_comm]
    exact hc
  rw [(mem_minimizers_iff_optimalValue.mp (B.optimal hp hd).1).2, map_add,
    inner_add_left, inner_add_right, inner_add_right, B.solve.adjoint_inner_left, add_assoc _
      ⟪dc, B.solve b⟫]

theorem shadow_price (hc : 0 ≤ B.reducedCost c) (b' : Y) :
    (⟪B.solve.adjoint c, b'⟫ : EReal) ≤ optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b') := by
  rw [real_inner_comm]
  exact le_optimalValue_iff.mpr fun _ hx => EReal.coe_le_coe
    (lp_weak_duality hx (mem_lpDualFeasible_iff.mpr hc))

variable [DecidableEq ι] {i j : ι}

omit [FiniteDimensional ℝ Y] in
theorem revised_solve (hj : j ∉ B.basic) (hi : B.direction j i < 0) (y : Y) :
    (B.pivot hj hi).solve y = B.solve y - (B.solve y i / B.direction j i) • B.direction j := by
  rw [pivot_solve, div_neg, neg_smul, sub_eq_add_neg]

theorem revised_price (hj : j ∉ B.basic) (hi : B.direction j i < 0) (c : X) :
    (B.pivot hj hi).solve.adjoint c = B.solve.adjoint c -
      (B.reducedCost c j / B.direction j i) • B.solve.adjoint (EuclideanSpace.single i 1) := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, revised_solve, inner_sub_right, real_inner_smul_right,
    cost_direction, inner_sub_left, real_inner_smul_left, B.solve.adjoint_inner_left,
    B.solve.adjoint_inner_left, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

theorem revised_cost (hj : j ∉ B.basic) (hi : B.direction j i < 0) (c : X) (k : ι) :
    (B.pivot hj hi).reducedCost c k = B.reducedCost c k +
      B.reducedCost c j / B.direction j i * B.solve (A (EuclideanSpace.single k 1)) i := by
  rw [← cost_direction, direction, revised_solve, sub_sub_eq_add_sub, add_sub_right_comm,
    inner_add_right, real_inner_smul_right, B.cost_direction, ← B.cost_direction c k]
  congr 1
  ring

end Optimlib.LPBasis
