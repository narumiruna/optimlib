/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.LogDetBarrier

open SymmetricMatrix

noncomputable section

local notation "S₂" => SymmetricMatrix (Fin 2)
local notation "A₂" => traceCLM (Fin 2)
local notation "K₂" => positiveSemidefiniteCone (Fin 2)

/-- The cost pairs with both off-diagonal entries. -/
def cost : S₂ := ofMatrix !![0, 1; 1, 0] (by
  apply Matrix.IsHermitian.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num)

private theorem trace_surjective : Function.Surjective A₂ := by
  intro y
  refine ⟨(y / 2) • (1 : S₂), ?_⟩
  norm_num [map_smul]

private theorem barrier : ConicBarrier K₂ negLogDet logDetHessian 2 := by
  simpa using conicBarrier_negLogDet (Fin 2)

private theorem one_posDef : (1 : S₂).toMatrix.PosDef := Matrix.PosDef.one

private theorem hessian_one (u : S₂) : logDetHessian 1 u = u := by
  apply SymmetricMatrix.ext
  simp [toMatrix_logDetHessian]

private theorem gradient_one : gradient negLogDet (1 : S₂) = -1 := by
  apply SymmetricMatrix.ext
  simp [gradient_negLogDet one_posDef]

/-- At the identity the Newton direction is entirely off diagonal. -/
theorem pair (t : ℝ) : pathPair A₂ cost negLogDet logDetHessian t 1 = (-t • cost, 1) := by
  apply barrier.pair_eq trace_surjective (mem_interior_positiveSemidefiniteCone_iff.mpr one_posDef)
  constructor
  · rw [hessian_one, adjoint_traceCLM_apply, one_smul, gradient_one, neg_smul, neg_add, neg_neg]
  · simp [cost, Matrix.trace_fin_two]

theorem initial_decrement : pathDecrement A₂ cost negLogDet logDetHessian (1 / 16) 1 =
    Real.sqrt 2 / 16 := by
  rw [pathDecrement, pair, localNorm_smul, localNorm, hessian_one, inner_eq_trace]
  norm_num [cost, Matrix.mul_fin_two, Matrix.trace_fin_two]
  ring

theorem initial_near : PathNear K₂ A₂ 2 cost negLogDet logDetHessian (1 / 16) 1 := by
  refine ⟨by norm_num, mem_interior_positiveSemidefiniteCone_iff.mpr one_posDef,
    by norm_num, ?_⟩
  rw [initial_decrement, div_le_iff₀ (by norm_num : (0 : ℝ) < 16), Real.sqrt_le_iff]
  norm_num

/-- The first update uses the increased weight, changes both off-diagonal entries,
and leaves the diagonal and the trace unchanged. -/
theorem first_update :
    let t := pathFactor 2 * (1 / 16)
    let x := pathPoint A₂ cost negLogDet logDetHessian 2 (1 / 16) 1 1
    x.toMatrix = !![1, -t; -t, 1] ∧ x.toMatrix 0 1 < 0 ∧
    PathNear K₂ A₂ 2 cost negLogDet logDetHessian t x ∧
    pathDecrement A₂ cost negLogDet logDetHessian t x ≤ 1 / 9 := by
  intro t x
  have h : x = 1 + (-t) • cost := by
    simp [x, pathPoint, pathWeight, pair, t]
  have he : x.toMatrix = !![1, -t; -t, 1] := by
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cost]
  refine ⟨he, ?_, ?_⟩
  · have ht : 0 < t := mul_pos (zero_lt_one.trans (one_lt_pathFactor barrier.one_le))
      (by norm_num)
    simp [he, ht]
  · rw [h]
    simpa only [pair] using barrier.step trace_surjective initial_near

/-- Every point remains positive definite and the current dual certificate has
geometrically decreasing gap bound, starting with `9 ν / (8 t₀) = 36`. -/
theorem iterate (k : ℕ) :
    let x := pathPoint A₂ cost negLogDet logDetHessian 2 (1 / 16) 1 k
    let y := pathDual A₂ cost negLogDet logDetHessian (pathWeight 2 (1 / 16) k) x
    PathNear K₂ A₂ 2 cost negLogDet logDetHessian (pathWeight 2 (1 / 16) k) x ∧
    y ∈ conicDualFeasible K₂ A₂ cost ∧
    0 ≤ pathGap A₂ 2 cost negLogDet logDetHessian 2 (1 / 16) 1 k ∧
    pathGap A₂ 2 cost negLogDet logDetHessian 2 (1 / 16) 1 k ≤ (pathFactor 2)⁻¹ ^ k * 36 := by
  refine ⟨barrier.iterate_near trace_surjective initial_near k,
    barrier.iterate_dual trace_surjective initial_near k, ?_⟩
  rw [show (36 : ℝ) = 9 * 2 / (8 * (1 / 16)) by norm_num]
  exact barrier.iterate_gap trace_surjective initial_near k

theorem step_count {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : pathCount 2 (1 / 16) ε ≤ k) :
    pathGap A₂ 2 cost negLogDet logDetHessian 2 (1 / 16) 1 k ≤ ε :=
  barrier.gap_le_epsilon trace_surjective initial_near hε hk

theorem sqrt_step_count {ε : ℝ} (hε : 0 < ε) :
    pathGap A₂ 2 cost negLogDet logDetHessian 2 (1 / 16) 1 (pathSqrtCount 2 (1 / 16) ε) ≤ ε :=
  step_count hε (pathCount_le_sqrtCount barrier.one_le)

/-- With zero cost the identity is an exact center. At `t = 1/2` the old SDP
central equations give `μ = 2` and the trace gap is `4`. -/
theorem exact_center :
    let y := pathDual A₂ 0 negLogDet logDetHessian (1 / 2) 1
    ((0 : S₂) - (A₂).adjoint y).toMatrix = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ((0 : S₂).toMatrix * (1 : S₂).toMatrix).trace - ⟪(2 : ℝ), y⟫ = 4 := by
  have hp : pathPair A₂ 0 negLogDet logDetHessian (1 / 2) 1 = (0, 1) := by
    apply barrier.pair_eq trace_surjective
      (mem_interior_positiveSemidefiniteCone_iff.mpr one_posDef)
    exact ⟨by simp [gradient_one], by simp⟩
  have hl : pathDecrement A₂ 0 negLogDet logDetHessian (1 / 2) 1 = 0 := by
    rw [pathDecrement, hp]
    exact localNorm_zero _
  have h := sdp_exact_center_of_pathDecrement_eq_zero trace_surjective one_posDef
    (by norm_num : A₂ 1 = 2) (by norm_num) hl
  constructor
  · simpa using h.2.1
  · convert h.2.2.2.2.2 using 1
    norm_num

/-- A singular feasible point has the same trace, but the extended barrier is
infinite. The totalized local norm vanishes on every direction, so even a zero
decrement would not suffice without strict feasibility. -/
theorem singular_feasible :
    let x := ofMatrix _ (Matrix.isHermitian_diagonal ![(2 : ℝ), 0])
    x ∈ conicFeasible K₂ A₂ 2 ∧ x.toMatrix.det = 0 ∧ sdpLogBarrier x = ⊤ ∧
    ¬ PathNear K₂ A₂ 2 cost negLogDet logDetHessian (1 / 16) x ∧
    (∀ d, localNorm (logDetHessian x) d = 0) ∧
    pathDecrement A₂ cost negLogDet logDetHessian (1 / 16) x = 0 := by
  intro x
  have hx : x.toMatrix.PosSemidef := by
    norm_num [x, Matrix.posSemidef_diagonal_iff]
  have hd : x.toMatrix.det = 0 := by norm_num [x, Matrix.det_diagonal, Fin.prod_univ_two]
  have hn : ¬x.toMatrix.PosDef := fun h => h.det_pos.ne' hd
  refine ⟨mem_sdpFeasible_iff.mpr ⟨by norm_num [x, Matrix.trace_fin_two], hx⟩, hd,
    by_contradiction (fun h => hn (sdpLogBarrier_ne_top_iff.mp h)),
    fun h => hn (mem_interior_positiveSemidefiniteCone_iff.mp h.mem), ?_⟩
  have hi := Matrix.nonsing_inv_apply_not_isUnit x.toMatrix (by simp [hd])
  have hz (d : S₂) : localNorm (logDetHessian x) d = 0 := by
    simp [localNorm, inner_eq_trace, toMatrix_logDetHessian, hi]
  exact ⟨hz, hz _⟩

end

end Optimlib.Examples.LogDetBarrier

#print axioms Optimlib.SymmetricMatrix.contDiffAt_negLogDet
#print axioms Optimlib.SymmetricMatrix.gradient_negLogDet
#print axioms Optimlib.SymmetricMatrix.logDetHessian
#print axioms Optimlib.SymmetricMatrix.toMatrix_logDetHessian
#print axioms Optimlib.SymmetricMatrix.hasFDerivAt_gradient_negLogDet
#print axioms Optimlib.SymmetricMatrix.inner_logDetHessian
#print axioms Optimlib.SymmetricMatrix.hasDerivAt_inner_logDetHessian
#print axioms Optimlib.SymmetricMatrix.norm_le_trace_of_posSemidef
#print axioms Optimlib.SymmetricMatrix.localNorm_logDetHessian
#print axioms Optimlib.conicBarrier_negLogDet
#print axioms Optimlib.sdp_exact_center_of_pathDecrement_eq_zero
#print axioms Optimlib.Examples.LogDetBarrier.cost
#print axioms Optimlib.Examples.LogDetBarrier.pair
#print axioms Optimlib.Examples.LogDetBarrier.initial_decrement
#print axioms Optimlib.Examples.LogDetBarrier.initial_near
#print axioms Optimlib.Examples.LogDetBarrier.first_update
#print axioms Optimlib.Examples.LogDetBarrier.iterate
#print axioms Optimlib.Examples.LogDetBarrier.step_count
#print axioms Optimlib.Examples.LogDetBarrier.sqrt_step_count
#print axioms Optimlib.Examples.LogDetBarrier.exact_center
#print axioms Optimlib.Examples.LogDetBarrier.singular_feasible
