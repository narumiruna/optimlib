/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.OrthantBarrier

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "A" => innerSL ℝ (!₂[1, 1] : V)
local notation "c" => (!₂[1, 0] : V)
local notation "x₀" => (!₂[1, 2] : V)
local notation "K" => nonnegOrthant (Fin 2)

private theorem surj : Function.Surjective A := by
  intro t
  refine ⟨!₂[t, 0], ?_⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two]

private theorem pos : ∀ i, 0 < (x₀) i := by
  intro i
  fin_cases i <;> norm_num

private theorem mem : x₀ ∈ interior (K : Set V) :=
  (mem_interior_nonnegOrthant _).mpr pos

private theorem feasible : A x₀ = 3 := by
  norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]

private theorem barrier : ConicBarrier K lpLogBarrier lpBarrierHessian 2 := by
  simpa using orthantBarrier (Fin 2)

/-- The same strictly feasible point gives different Newton solves as the weight varies. -/
theorem pair (t : ℝ) :
    pathPair A c lpLogBarrier lpBarrierHessian t x₀ =
      (!₂[(2 - 4 * t) / 5, (4 * t - 2) / 5], (3 - t) / 5) := by
  apply barrier.pair_eq surj mem
  constructor
  · rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
    refine PiLp.ext fun i => ?_
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      lpBarrierHessian_apply, gradient_lpLogBarrier_apply pos]
    fin_cases i <;> norm_num <;> ring
  · norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    ring

theorem decrement_sq (t : ℝ) :
    pathDecrement A c lpLogBarrier lpBarrierHessian t x₀ ^ 2 = (2 * t - 1) ^ 2 / 5 := by
  rw [pathDecrement, pair, localNorm_lpBarrierHessian_sq]
  norm_num [Fin.sum_univ_two]
  ring

private theorem decrement_nonneg (t : ℝ) :
    0 ≤ pathDecrement A c lpLogBarrier lpBarrierHessian t x₀ :=
  localNorm_nonneg _ _

/-- This weight gives a nonzero decrement below `1/8`. -/
theorem initial_decrement :
    pathDecrement A c lpLogBarrier lpBarrierHessian (3 / 5) x₀ = 1 / (5 * Real.sqrt 5) := by
  apply (sq_eq_sq₀ (decrement_nonneg _) (by positivity)).mp
  rw [decrement_sq, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem initial : PathNear K A 3 c lpLogBarrier lpBarrierHessian (3 / 5) x₀ := by
  refine ⟨by norm_num, mem, feasible, le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [decrement_sq]
  norm_num

/-- The first correction uses the new weight. It moves the first coordinate strictly down. -/
theorem first_step :
    let s := pathWeight 2 (3 / 5) 1
    let x₁ := pathPoint A c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ 1
    x₁ 0 < (x₀) 0 ∧ PathNear K A 3 c lpLogBarrier lpBarrierHessian s x₁ ∧
      pathDecrement A c lpLogBarrier lpBarrierHessian s x₁ ≤ 1 / 9 := by
  simp only [pathPoint, pathWeight, zero_add, pow_one]
  refine ⟨?_, barrier.step surj initial⟩
  rw [pair, PiLp.add_apply]
  norm_num
  linarith only [one_lt_pathFactor (by norm_num : (1 : ℝ) ≤ 2)]

/-- The primal iterates stay near the path, and the recomputed dual points are LP feasible. -/
theorem iterate (k : ℕ) :
    let t := pathWeight 2 (3 / 5) k
    let x := pathPoint A c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ k
    PathNear K A 3 c lpLogBarrier lpBarrierHessian t x ∧
      pathDual A c lpLogBarrier lpBarrierHessian t x ∈ lpDualFeasible A c := by
  refine ⟨barrier.iterate_near surj initial k, ?_⟩
  rw [← conicDualFeasible_nonnegOrthant]
  exact barrier.iterate_dual surj initial k

theorem gap (k : ℕ) :
    0 ≤ pathGap A 3 c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ k ∧
    pathGap A 3 c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ k ≤
      (pathFactor 2)⁻¹ ^ k * (15 / 4) := by
  convert barrier.iterate_gap surj initial k using 3
  norm_num

theorem gap_limit :
    Tendsto (pathGap A 3 c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀) atTop (𝓝 0) :=
  barrier.tendsto_gap surj initial

theorem tolerance {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : pathCount 2 (3 / 5) ε ≤ k) :
    pathGap A 3 c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ k ≤ ε :=
  barrier.gap_le_epsilon surj initial hε hk

theorem sqrt_count {ε : ℝ} (hε : 0 < ε) :
    pathGap A 3 c lpLogBarrier lpBarrierHessian 2 (3 / 5) x₀ (pathSqrtCount 2 (3 / 5) ε) ≤ ε :=
  tolerance hε (pathCount_le_sqrtCount barrier.one_le)

/-- At weight one strict feasibility still holds, but the near-path hypothesis fails. -/
theorem outside : 1 / 8 < pathDecrement A c lpLogBarrier lpBarrierHessian 1 x₀ ∧
    ¬ PathNear K A 3 c lpLogBarrier lpBarrierHessian 1 x₀ := by
  have h : 1 / 8 < pathDecrement A c lpLogBarrier lpBarrierHessian 1 x₀ := by
    apply (sq_lt_sq₀ (by norm_num) (decrement_nonneg _)).mp
    rw [decrement_sq]
    norm_num
  exact ⟨h, fun hn => h.not_ge hn.small⟩

/-- At weight `1/2`, the central LP triple uses `μ = 2` and both gap formulas give four. -/
theorem exact_center :
    let y := pathDual A c lpLogBarrier lpBarrierHessian (1 / 2) x₀
    pathDecrement A c lpLogBarrier lpBarrierHessian (1 / 2) x₀ = 0 ∧
      LPCentral A 3 c 2 ⟨x₀, y, c - (A).adjoint y⟩ ∧
      ⟪c, x₀⟫ - ⟪(3 : ℝ), y⟫ = 2 / (1 / 2) ∧ ⟪c, x₀⟫ - ⟪(3 : ℝ), y⟫ = 4 := by
  intro y
  have hl : pathDecrement A c lpLogBarrier lpBarrierHessian (1 / 2) x₀ = 0 := by
    have h := decrement_sq (1 / 2)
    norm_num at h
    exact h
  have hc : LPCentral A 3 c 2 ⟨x₀, y, c - (A).adjoint y⟩ := by
    convert lpCentral_of_pathDecrement_eq_zero surj mem feasible (by norm_num) hl using 1
    norm_num
  refine ⟨hl, hc, (barrier.exact_center surj mem feasible (by norm_num) hl).2, ?_⟩
  exact hc.gap_eq.trans (by norm_num)

end Optimlib.Examples.OrthantBarrier

#print axioms Optimlib.mem_interior_nonnegOrthant
#print axioms Optimlib.lpBarrierHessian
#print axioms Optimlib.lpBarrierHessian_apply
#print axioms Optimlib.gradient_lpLogBarrier_apply
#print axioms Optimlib.localNorm_lpBarrierHessian_sq
#print axioms Optimlib.orthantBarrier
#print axioms Optimlib.lpCentral_of_pathDecrement_eq_zero
#print axioms Optimlib.Examples.OrthantBarrier.pair
#print axioms Optimlib.Examples.OrthantBarrier.decrement_sq
#print axioms Optimlib.Examples.OrthantBarrier.initial_decrement
#print axioms Optimlib.Examples.OrthantBarrier.initial
#print axioms Optimlib.Examples.OrthantBarrier.first_step
#print axioms Optimlib.Examples.OrthantBarrier.iterate
#print axioms Optimlib.Examples.OrthantBarrier.gap
#print axioms Optimlib.Examples.OrthantBarrier.gap_limit
#print axioms Optimlib.Examples.OrthantBarrier.tolerance
#print axioms Optimlib.Examples.OrthantBarrier.sqrt_count
#print axioms Optimlib.Examples.OrthantBarrier.outside
#print axioms Optimlib.Examples.OrthantBarrier.exact_center
