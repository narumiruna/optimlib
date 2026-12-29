/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# One correction on the positive ray

Minimize `9x/8` over `x ≥ 0` with no equalities. At `x = t = 1`, the initial
and shifted decrements attain the bounds `1/8` and `19/80`, respectively.
-/

set_option autoImplicit false

namespace Optimlib.Examples.PathRay

local notation "K" => ProperCone.nonneg ℝ ℝ
local notation "A" => (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 0))
local notation "c₀" => (9 / 8 : ℝ)
local notation "φ" => (fun x : ℝ => -Real.log x)
local notation "H" => negLogHessian
local notation "gap" => pathGap A 0 c₀ φ H 1 1 1

theorem barrier : ConicBarrier K φ H 1 := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [ProperCone.coe_nonneg, interior_Ici]
  · exact hasLocalHessian_negLog
  · exact hessianPosOn_negLog
  · exact mixedSelfConcordantOn_negLog
  · exact dikinOn_negLog
  · intro x hx
    have h : 0 < x := hx
    simp [negLogHessian, gradient_negLog h]
    field_simp
  · intro x hx
    have h : 0 < x := hx
    simp [gradient_negLog h, h.ne']
  · intro x hx z hz
    have h : 0 < x := hx
    rw [localNorm_negLogHessian h, abs_of_nonneg hz, gradient_negLog h, Real.inner_apply]
    simp [div_eq_mul_inv, mul_comm]

theorem surjective : Function.Surjective A := fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- At the starting point the Newton equation is `d = 1 - 9t/8`. -/
theorem pair (t : ℝ) : pathPair A c₀ φ H t 1 = (1 - t * c₀, 0) := by
  apply barrier.pair_eq surjective (by simp [ProperCone.coe_nonneg])
  refine ⟨?_, rfl⟩
  simp [negLogHessian, gradient_negLog zero_lt_one]
  ring

theorem start : PathNear K A 0 c₀ φ H 1 1 ∧ pathDecrement A c₀ φ H 1 1 = 1 / 8 := by
  have hd : pathDecrement A c₀ φ H 1 1 = 1 / 8 := by
    norm_num [pathDecrement, pair, localNorm_negLogHessian zero_lt_one]
  exact ⟨⟨zero_lt_one, by simp [ProperCone.coe_nonneg], rfl, hd.le⟩, hd⟩

/-- The geometric upper bound is sharp at update count zero. -/
theorem zero_updates :
    pathWeight 1 1 0 = 1 ∧ pathPoint A c₀ φ H 1 1 1 0 = 1 ∧ gap 0 = 9 / 8 := by
  simp [pathWeight, pathPoint, pathGap]

/-- Solving at the old weight would give `7/8`, not the actual first iterate. -/
theorem first_update :
    let s := pathWeight 1 1 1
    let z := pathPoint A c₀ φ H 1 1 1 1
    s = 11 / 10 ∧ pathDecrement A c₀ φ H s 1 = 19 / 80 ∧
      (pathPair A c₀ φ H s 1).1 = -19 / 80 ∧ z = 61 / 80 ∧ z ≠ 1 ∧
      1 + (pathPair A c₀ φ H 1 1).1 = 7 / 8 ∧ z ≠ 1 + (pathPair A c₀ φ H 1 1).1 ∧
      PathNear K A 0 c₀ φ H s z ∧ pathDecrement A c₀ φ H s z ≤ 1 / 9 := by
  intro s z
  have hs : s = 11 / 10 := by norm_num [s, pathWeight, pathFactor]
  have hz : z = 61 / 80 := by
    change 1 + (pathPair A c₀ φ H s 1).1 = _
    norm_num [pair, hs]
  refine ⟨hs, ?_, ?_, hz, ?_, ?_, ?_, ?_⟩
  · norm_num [pathDecrement, pair, hs, localNorm_negLogHessian zero_lt_one]
  · norm_num [pair, hs]
  · norm_num [hz]
  · norm_num [pair]
  · norm_num [hz, pair]
  · simpa [z, s, pathPoint, pathWeight] using barrier.step surjective start.1

theorem large_tolerance :
    pathCount 1 1 2 = 0 ∧ pathSqrtCount 1 1 2 = 0 ∧ gap 0 ≤ 2 := by
  have hs : pathSqrtCount 1 1 2 = 0 := by
    have hl : Real.log (9 * 1 / (8 * 1) / 2) ≤ 0 := Real.log_nonpos (by norm_num) (by norm_num)
    rw [pathSqrtCount, max_eq_left hl, mul_zero, Nat.ceil_zero]
  have hc := (pathCount_le_sqrtCount (t := 1) (ε := 2) (le_refl 1)).trans hs.le
  exact ⟨Nat.eq_zero_of_le_zero hc, hs, barrier.gap_le_epsilon surjective start.1 (by norm_num) hc⟩

theorem small_tolerance :
    let ε : ℝ := 1 / 100
    ε < gap 0 ∧ 0 < pathCount 1 1 ε ∧ pathCount 1 1 ε ≤ pathSqrtCount 1 1 ε ∧
      gap (pathCount 1 1 ε) ≤ ε ∧ gap (pathSqrtCount 1 1 ε) ≤ ε := by
  intro ε
  have he : 0 < ε := by norm_num [ε]
  have hc := pathCount_le_sqrtCount (t := 1) (ε := ε) (le_refl 1)
  refine ⟨by norm_num [ε, zero_updates.2.2], ?_, hc,
    barrier.gap_le_epsilon surjective start.1 he le_rfl,
    barrier.gap_le_epsilon surjective start.1 he hc⟩
  exact Nat.ceil_pos.mpr (lt_max_of_lt_right (div_pos (Real.log_pos (by norm_num [ε]))
    (Real.log_pos (one_lt_pathFactor le_rfl))))

/-- At zero weight the formal bound divides by zero and misses the initial gap. -/
theorem zero_weight :
    ¬ PathNear K A 0 c₀ φ H 0 1 ∧ pathDecrement A c₀ φ H 0 1 = 1 ∧
      9 * 1 / (8 * 0) < pathGap A 0 c₀ φ H 1 0 1 0 := by
  refine ⟨fun h => (lt_irrefl 0) h.weight, ?_, ?_⟩
  · norm_num [pathDecrement, pair, localNorm_negLogHessian zero_lt_one]
  · norm_num [pathGap, pathPoint, Real.inner_apply]

/-- Both formulas return zero, but no finite iterate attains zero gap. -/
theorem zero_tolerance :
    pathCount 1 1 0 = 0 ∧ pathSqrtCount 1 1 0 = 0 ∧ ∀ k, 0 < gap k := by
  refine ⟨by simp [pathCount], by simp [pathSqrtCount], ?_⟩
  intro k
  have hx := (barrier.iterate_near surjective start.1 k).mem
  rw [ProperCone.coe_nonneg, interior_Ici, Set.mem_Ioi] at hx
  simpa [pathGap, Real.inner_apply] using mul_pos (by norm_num : 0 < c₀) hx

end Optimlib.Examples.PathRay

#print axioms Optimlib.pathFactor
#print axioms Optimlib.pathWeight
#print axioms Optimlib.pathPoint
#print axioms Optimlib.pathGap
#print axioms Optimlib.PathNear
#print axioms Optimlib.PathNear.mk
#print axioms Optimlib.PathNear.weight
#print axioms Optimlib.PathNear.mem
#print axioms Optimlib.PathNear.eq
#print axioms Optimlib.PathNear.small
#print axioms Optimlib.pathCount
#print axioms Optimlib.pathSqrtCount
#print axioms Optimlib.one_lt_pathFactor
#print axioms Optimlib.pathWeight_succ
#print axioms Optimlib.pathCount_le_sqrtCount
#print axioms Optimlib.ConicBarrier.shift_bound
#print axioms Optimlib.ConicBarrier.shifted_decrement
#print axioms Optimlib.ConicBarrier.step
#print axioms Optimlib.ConicBarrier.iterate_near
#print axioms Optimlib.ConicBarrier.iterate_dual
#print axioms Optimlib.ConicBarrier.iterate_gap
#print axioms Optimlib.ConicBarrier.tendsto_gap
#print axioms Optimlib.ConicBarrier.gap_le_epsilon
#print axioms Optimlib.Examples.PathRay.barrier
#print axioms Optimlib.Examples.PathRay.surjective
#print axioms Optimlib.Examples.PathRay.pair
#print axioms Optimlib.Examples.PathRay.start
#print axioms Optimlib.Examples.PathRay.zero_updates
#print axioms Optimlib.Examples.PathRay.first_update
#print axioms Optimlib.Examples.PathRay.large_tolerance
#print axioms Optimlib.Examples.PathRay.small_tolerance
#print axioms Optimlib.Examples.PathRay.zero_weight
#print axioms Optimlib.Examples.PathRay.zero_tolerance
