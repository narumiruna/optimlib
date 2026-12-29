/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# A log-determinant path on the reduced SDP

The original equations are `X₁₁ + X₂₂ = 2` and `X₃₃ = 0`. On the leading
block only the trace equation remains. We lift the primal iterates, but the
dual certificates and the geometric gap estimate refer to the reduced SDP.
-/

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.ReducedSDPPath

open SymmetricMatrix

noncomputable section

local notation "S₂" => SymmetricMatrix (Fin 2)
local notation "S₃" => SymmetricMatrix (Fin 3)
local notation "K₂" => positiveSemidefiniteCone (Fin 2)
local notation "K₃" => positiveSemidefiniteCone (Fin 3)
local notation "T" => traceCLM (Fin 2)

/-- Include the two coordinates that remain after the cut. -/
def U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- Both equality rows of the original SDP. -/
def equations : S₃ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => !₂[X.toMatrix 0 0 + X.toMatrix 1 1, X.toMatrix 2 2]
    map_add' := by
      intro X Y
      ext i
      fin_cases i <;> simp [add_add_add_comm]
    map_smul' := by
      intro a X
      ext i
      fin_cases i <;> simp [mul_add] }

/-- The two entries coupling the leading block to the last coordinate have opposite signs. -/
def cost : S₃ := ofMatrix !![0, 1, 1; 1, 0, -1; 1, -1, 0] (by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num)

/-- Restrict the original cost to the leading block. -/
def reducedCost : S₂ := psdCompress U cost

/-- Compression keeps exactly the two off-diagonal entries of the leading block. -/
theorem reducedCost_matrix : reducedCost.toMatrix = !![0, 1; 1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [reducedCost, U, cost, Matrix.mul_apply, Fin.sum_univ_three]

/-- The zero row is redundant on the lifted face. -/
theorem lift_equations (Z : S₂) : equations (psdLift U Z) = !₂[T Z, 0] := by
  simp [equations, U, Matrix.mul_apply, Matrix.vecMul_apply, dotProduct, Fin.sum_univ_two,
    Matrix.trace_fin_two]

/-- The remaining constraint has full row rank. -/
theorem trace_surjective : Function.Surjective T := by
  intro y
  refine ⟨(y / 2) • (1 : S₂), ?_⟩
  norm_num [map_smul]

/-- The barrier degree is the size of the reduced block. -/
theorem barrier : ConicBarrier K₂ negLogDet logDetHessian 2 := by
  simpa using conicBarrier_negLogDet (Fin 2)

/-- The reduced cone contains the starting point in its interior. -/
theorem one_mem : (1 : S₂) ∈ interior (K₂ : Set S₂) :=
  mem_interior_positiveSemidefiniteCone_iff.mpr Matrix.PosDef.one

/-- At the identity the local Hessian acts as the identity. -/
theorem hessian_at_one (d : S₂) : logDetHessian 1 d = d := by
  apply SymmetricMatrix.ext
  simp [toMatrix_logDetHessian]

/-- At the identity the Newton multiplier cancels the radial gradient. -/
theorem pair (t : ℝ) :
    pathPair T reducedCost negLogDet logDetHessian t 1 = (-t • reducedCost, 1) := by
  apply barrier.pair_eq trace_surjective one_mem
  constructor
  · rw [hessian_at_one, adjoint_traceCLM_apply, one_smul, neg_smul, neg_add,
      ← barrier.radial 1 one_mem, hessian_at_one]
  · rw [map_smul, traceCLM_apply, reducedCost_matrix]
    simp [Matrix.trace_fin_two]

/-- Both off-diagonal entries contribute to the squared local norm. -/
theorem decrement {t : ℝ} (ht : 0 ≤ t) :
    pathDecrement T reducedCost negLogDet logDetHessian t 1 = t * Real.sqrt 2 := by
  rw [pathDecrement, pair, localNorm_smul, abs_neg, abs_of_nonneg ht, localNorm,
    hessian_at_one, inner_eq_trace, reducedCost_matrix]
  norm_num [Matrix.mul_fin_two, Matrix.trace_fin_two]

/-- The smaller initial weight meets the decrement threshold `1/8`. -/
theorem initial_near : PathNear K₂ T 2 reducedCost negLogDet logDetHessian (1 / 16) 1 := by
  refine ⟨by norm_num, one_mem, by norm_num, ?_⟩
  rw [decrement (by norm_num), div_mul_eq_mul_div, one_mul,
    div_le_iff₀ (by norm_num : (0 : ℝ) < 16), Real.sqrt_le_iff]
  norm_num

/-- Strict feasibility alone does not justify starting at unit weight. -/
theorem unit_weight_not_near : ¬ PathNear K₂ T 2 reducedCost negLogDet logDetHessian 1 1 := by
  intro h
  have hd := h.small
  rw [decrement zero_le_one, one_mul, Real.sqrt_le_iff] at hd
  norm_num at hd

local notation "point" => pathPoint T reducedCost negLogDet logDetHessian 2 (1 / 16) 1
local notation "gap" => pathGap T 2 reducedCost negLogDet logDetHessian 2 (1 / 16) 1

/-- Every lifted iterate satisfies both original equations and preserves the objective. -/
theorem lifted_feasible (k : ℕ) :
    psdLift U (point k) ∈ conicFeasible K₃ equations !₂[2, 0] ∧
    ⟪cost, psdLift U (point k)⟫ = ⟪reducedCost, point k⟫ := by
  have hx := barrier.iterate_near trace_surjective initial_near k
  refine ⟨⟨?_, psdLift_mem U (interior_subset hx.mem)⟩, ?_⟩
  · rw [lift_equations, hx.eq]
  · rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_psdLift, reducedCost]

/-- The current Newton solve certifies dual feasibility in the two-dimensional block. -/
theorem reduced_dual (k : ℕ) :
    pathDual T reducedCost negLogDet logDetHessian (pathWeight 2 (1 / 16) k) (point k) ∈
      conicDualFeasible K₂ T reducedCost :=
  barrier.iterate_dual trace_surjective initial_near k

/-- The factor `36` is `9ν / (8t₀)` for `ν = 2` and `t₀ = 1/16`. -/
theorem gap_bound (k : ℕ) : 0 ≤ gap k ∧ gap k ≤ 36 * (pathFactor 2)⁻¹ ^ k := by
  rw [mul_comm (36 : ℝ), show (36 : ℝ) = 9 * 2 / (8 * (1 / 16)) by norm_num]
  exact barrier.iterate_gap trace_surjective initial_near k

/-- The reduced primal-dual gap tends to zero along the actual updates. -/
theorem gap_tendsto : Tendsto gap atTop (𝓝 0) :=
  barrier.tendsto_gap trace_surjective initial_near

end

end Optimlib.Examples.ReducedSDPPath

#print axioms Optimlib.Examples.ReducedSDPPath.U
#print axioms Optimlib.Examples.ReducedSDPPath.equations
#print axioms Optimlib.Examples.ReducedSDPPath.cost
#print axioms Optimlib.Examples.ReducedSDPPath.reducedCost
#print axioms Optimlib.Examples.ReducedSDPPath.reducedCost_matrix
#print axioms Optimlib.Examples.ReducedSDPPath.lift_equations
#print axioms Optimlib.Examples.ReducedSDPPath.trace_surjective
#print axioms Optimlib.Examples.ReducedSDPPath.barrier
#print axioms Optimlib.Examples.ReducedSDPPath.one_mem
#print axioms Optimlib.Examples.ReducedSDPPath.hessian_at_one
#print axioms Optimlib.Examples.ReducedSDPPath.pair
#print axioms Optimlib.Examples.ReducedSDPPath.decrement
#print axioms Optimlib.Examples.ReducedSDPPath.initial_near
#print axioms Optimlib.Examples.ReducedSDPPath.unit_weight_not_near
#print axioms Optimlib.Examples.ReducedSDPPath.lifted_feasible
#print axioms Optimlib.Examples.ReducedSDPPath.reduced_dual
#print axioms Optimlib.Examples.ReducedSDPPath.gap_bound
#print axioms Optimlib.Examples.ReducedSDPPath.gap_tendsto
