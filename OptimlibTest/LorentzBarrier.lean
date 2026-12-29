/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Newton corrections on a slice of the Lorentz cone

Minimize the spatial coordinate on the slice `s = 1`. The initial point is
`(1, 0)`, and the first correction uses the increased weight, not `1/10`.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.LorentzBarrier

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "K" => secondOrderCone ℝ
local notation "A" => WithLp.fstL 2 ℝ ℝ ℝ
local notation "c" => vec (0, 1)
local notation "x₀" => socUnit ℝ
local notation "φ" => socLogBarrier
local notation "H" => socLogBarrierHessian

private theorem surj : Function.Surjective A := fun s => ⟨vec (s, 0), rfl⟩

private theorem adjoint (w : ℝ) : (A).adjoint w = vec (w, 0) := by
  apply ext_inner_left ℝ
  intro z
  simp [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]

private theorem strict : x₀ ∈ interior (K : Set V) := by
  simp [mem_interior_secondOrderCone, socUnit]

/-- Solve the equality-constrained equations at the initial point for any weight. -/
theorem initial_pair (t : ℝ) : pathPair A c φ H t x₀ = (vec (0, -t / 2), 2) := by
  apply (socLogBarrier_conicBarrier ℝ).pair_eq surj strict
  refine ⟨?_, rfl⟩
  rw [socLogBarrierHessian_unit, adjoint, gradient_socLogBarrier strict]
  norm_num [socLogBarrierGradient, socReflect, socUnit, socDet, WithLp.ext_iff, Prod.ext_iff]
  ring

theorem initial_correction : (pathPair A c φ H (1 / 10) x₀).1 ≠ 0 ∧
    pathDecrement A c φ H (1 / 10) x₀ = Real.sqrt 2 / 20 := by
  rw [pathDecrement, initial_pair]
  constructor
  · norm_num [WithLp.ext_iff, Prod.ext_iff]
  · apply (sq_eq_sq₀ (localNorm_nonneg _ _) (by positivity)).mp
    rw [(socLogBarrier_conicBarrier ℝ).hessian.localNorm_sq strict, socLogBarrierHessian_unit,
      div_pow, Real.sq_sqrt zero_le_two]
    norm_num [WithLp.prod_inner_apply]

theorem initial_near : PathNear K A 1 c φ H (1 / 10) x₀ := by
  refine ⟨by norm_num, strict, rfl, ?_⟩
  rw [initial_correction.2]
  have hs : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  linarith

/-- The first primal update is nonzero and the corrected decrement is at most `1/9`. -/
theorem first_step :
    let z := pathPoint A c φ H 2 (1 / 10) x₀ 1
    z = vec (1, -pathFactor 2 / 20) ∧ z ≠ x₀ ∧
    pathDecrement A c φ H (pathWeight 2 (1 / 10) 1) z ≤ 1 / 9 := by
  intro z
  have he : z = vec (1, -pathFactor 2 / 20) := by
    simp only [z, pathPoint, initial_pair]
    simp [pathWeight, socUnit, WithLp.ext_iff, Prod.ext_iff]
    ring
  refine ⟨he, ?_, ?_⟩
  · rw [he]
    have hp := (zero_lt_one.trans (one_lt_pathFactor (ν := 2) one_le_two)).ne'
    simp [WithLp.ext_iff, Prod.ext_iff, socUnit, hp]
  · simpa [z, pathPoint, pathWeight] using
      ((socLogBarrier_conicBarrier ℝ).step surj initial_near).2

/-- Each iterate has both a near-center guarantee and a feasible dual certificate. -/
theorem iterate (k : ℕ) :
    let z := pathPoint A c φ H 2 (1 / 10) x₀ k
    let t := pathWeight 2 (1 / 10) k
    PathNear K A 1 c φ H t z ∧ pathDual A c φ H t z ∈ conicDualFeasible K A c ∧
    0 ≤ pathGap A 1 c φ H 2 (1 / 10) x₀ k ∧
    pathGap A 1 c φ H 2 (1 / 10) x₀ k ≤ (pathFactor 2)⁻¹ ^ k * (45 / 2) := by
  have h := socLogBarrier_conicBarrier ℝ
  refine ⟨h.iterate_near surj initial_near k, h.iterate_dual surj initial_near k, ?_⟩
  simpa only [show (9 * 2 / (8 * (1 / 10)) : ℝ) = 45 / 2 by norm_num] using
    h.iterate_gap surj initial_near k

theorem step_count {ε : ℝ} (hε : 0 < ε) {k : ℕ} (hk : pathCount 2 (1 / 10) ε ≤ k) :
    pathGap A 1 c φ H 2 (1 / 10) x₀ k ≤ ε :=
  (socLogBarrier_conicBarrier ℝ).gap_le_epsilon surj initial_near hε hk

theorem sqrt_count {ε : ℝ} (hε : 0 < ε) :
    pathGap A 1 c φ H 2 (1 / 10) x₀ (pathSqrtCount 2 (1 / 10) ε) ≤ ε :=
  step_count hε (pathCount_le_sqrtCount one_le_two)

/-- On the same slice, `(1, -1/2)` is exactly central for `t = 4/3`. -/
theorem exact_center :
    let x := vec (1, -(1 / 2))
    pathDecrement A c φ H (4 / 3) x = 0 ∧ pathDual A c φ H (4 / 3) x = -2 ∧
    ⟪c, x⟫ - ⟪(1 : ℝ), pathDual A c φ H (4 / 3) x⟫ = 3 / 2 := by
  intro x
  have hx : x ∈ interior (K : Set V) := by norm_num [x, mem_interior_secondOrderCone]
  have hp : pathPair A c φ H (4 / 3) x = (0, 8 / 3) := by
    apply (socLogBarrier_conicBarrier ℝ).pair_eq surj hx
    refine ⟨?_, map_zero _⟩
    rw [map_zero, adjoint, gradient_socLogBarrier hx]
    norm_num [x, socLogBarrierGradient, socDet, socReflect, WithLp.ext_iff, Prod.ext_iff]
  have hl : pathDecrement A c φ H (4 / 3) x = 0 := by simp [pathDecrement, hp]
  refine ⟨hl, by norm_num [pathDual, hp], ?_⟩
  have hg := (socLogBarrier_central_of_zero_decrement surj hx (b := 1) rfl
    (by norm_num) hl).2.2
  simpa only [show (2 / (4 / 3) : ℝ) = 3 / 2 by norm_num] using hg

/-- Feasibility of the boundary point does not put it in the barrier domain. -/
theorem boundary : vec (1, 1) ∈ conicFeasible K A 1 ∧ socDet (vec (1, 1)) = 0 ∧
    ¬ PathNear K A 1 c φ H (1 / 10) (vec (1, 1)) := by
  refine ⟨⟨rfl, by norm_num⟩, by norm_num [socDet], fun h => ?_⟩
  have hpos := socDet_pos h.mem
  norm_num [socDet] at hpos

/-- On the scalar ray, this determinant barrier is twice the usual negative logarithm. -/
theorem scalar_ray {s : ℝ} (hs : 0 < s) :
    let x := WithLp.toLp 2 (s, (0 : EuclideanSpace ℝ (Fin 0)))
    φ x = -2 * Real.log s ∧ -⟪gradient φ x, x⟫ = 2 := by
  intro x
  constructor
  · simp [x, socLogBarrier, socDet, Real.log_pow]
  · exact (socLogBarrier_conicBarrier _).degree x (by simp [mem_interior_secondOrderCone, x, hs])

end Optimlib.Examples.LorentzBarrier

#print axioms Optimlib.socReflectL
#print axioms Optimlib.socReflectL_apply
#print axioms Optimlib.socLogBarrierHessian
#print axioms Optimlib.socLogBarrierHessian_apply
#print axioms Optimlib.socLogBarrierHessian_unit
#print axioms Optimlib.gradient_socLogBarrier
#print axioms Optimlib.socLogBarrier_conicBarrier
#print axioms Optimlib.socLogBarrier_central_of_zero_decrement
#print axioms Optimlib.Examples.LorentzBarrier.initial_pair
#print axioms Optimlib.Examples.LorentzBarrier.initial_correction
#print axioms Optimlib.Examples.LorentzBarrier.initial_near
#print axioms Optimlib.Examples.LorentzBarrier.first_step
#print axioms Optimlib.Examples.LorentzBarrier.iterate
#print axioms Optimlib.Examples.LorentzBarrier.step_count
#print axioms Optimlib.Examples.LorentzBarrier.sqrt_count
#print axioms Optimlib.Examples.LorentzBarrier.exact_center
#print axioms Optimlib.Examples.LorentzBarrier.boundary
#print axioms Optimlib.Examples.LorentzBarrier.scalar_ray
