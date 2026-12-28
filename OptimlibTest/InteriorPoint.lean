/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "A" => innerSL ℝ (!₂[1, 1] : V)
local notation "c" => (!₂[1, 2] : V)
local notation "z₀" => (⟨!₂[2, 1], 0, c⟩ : LPPoint (Fin 2) ℝ)
local notation "z₁" => (⟨!₂[81 / 40, 39 / 40], 3 / 40, !₂[37 / 40, 77 / 40]⟩ : LPPoint (Fin 2) ℝ)

/-- The equality `x₁ + x₂ = 3` has full row rank. -/
theorem lpShort_surjective : Function.Surjective A := by
  intro t
  refine ⟨!₂[t, 0], ?_⟩
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/-- For `min x₁ + 2x₂`, the initial pair is central at `μ = 2`. -/
theorem lpShort_central : LPCentral A 3 c 2 z₀ := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, by simp, by norm_num, ?_⟩
  · norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  · simp
  all_goals intro i; fin_cases i <;> norm_num

theorem lpShort_initial : LPNeighborhood A 3 c 2 z₀ ∧ (z₀).gap 3 c = 4 ∧
    (z₀).x ∈ minimizers (fun x => ⟪c, x⟫ + 2 * lpLogBarrier x) (lpBarrierDomain A 3) := by
  refine ⟨lpShort_central.neighborhood, ?_, lpShort_central.mem_minimizers⟩
  rw [LPPoint.gap, lpShort_central.gap_eq]
  norm_num

/-- The feasible line in direction `(1, -1)` has zero barrier-objective derivative. -/
theorem lpShort_stationary :
    let v : V := !₂[1, -1]
    HasDerivAt (fun t : ℝ => ⟪c, (z₀).x + t • v⟫ + 2 * lpLogBarrier ((z₀).x + t • v)) 0 0 := by
  intro v
  apply lpShort_central.stationary
  norm_num [v, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]

/-- Both primal variables move and the multiplier increases. -/
theorem lpShort_step : lpShortStep A 2 z₀ = z₁ := by
  let d : LPPoint (Fin 2) ℝ := ⟨!₂[1 / 40, -1 / 40], 3 / 40, !₂[-3 / 40, -3 / 40]⟩
  have hd : LPNewtonDirection A z₀ (lpShortRatio (Fintype.card (Fin 2)) * 2) d := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [d, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    · rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
      ext i
      fin_cases i <;> norm_num [d]
    · intro i
      fin_cases i <;> norm_num [d, lpShortRatio]
  rw [lpShort_initial.1.step_eq lpShort_surjective hd]
  refine LPPoint.ext (PiLp.ext fun i => ?_) (by simp [LPPoint.shift, d]) (PiLp.ext fun i => ?_) <;>
    fin_cases i <;> norm_num [LPPoint.shift, d]

/-- The next triple lies in the neighborhood but is no longer exactly central. -/
theorem lpShort_noncentral : LPNeighborhood A 3 c (15 / 8) z₁ ∧
    (z₁).gap 3 c = 15 / 4 ∧ ¬ LPCentral A 3 c (15 / 8) z₁ := by
  have h := lpShort_initial.1.step lpShort_surjective
  rw [lpShort_step] at h
  norm_num [lpShortRatio] at h
  refine ⟨h, ?_, fun hc => ?_⟩
  · rw [LPPoint.gap, h.gap_eq]
    norm_num
  · have hp := hc.product 0
    norm_num at hp

/-- The threshold for tolerance `15/4` is one step. -/
theorem lpShort_tolerance : (lpShortIterate A 2 z₀ 1).gap 3 c ≤ 15 / 4 := by
  apply lpShort_initial.1.gap_le_epsilon lpShort_surjective (by norm_num)
  have h : Real.log (15 / 16) ≠ 0 := (Real.log_neg (by norm_num) (by norm_num)).ne
  norm_num [lpShortRatio, div_self h]

/-- Strict feasibility alone is insufficient, even with the correct average parameter. -/
theorem lpShort_outside :
    let z : LPPoint (Fin 2) ℝ := ⟨!₂[1, 2], 0, c⟩
    LPStrictFeasible A 3 c z ∧ ¬ LPNeighborhood A 3 c (5 / 2) z := by
  intro z
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun h => ?_⟩
  · norm_num [z, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  · simp [z]
  · intro i; fin_cases i <;> norm_num [z]
  · intro i; fin_cases i <;> norm_num [z]
  · have hd := h.deviation
    norm_num [z, Fin.sum_univ_two] at hd

/-- At a feasible boundary pair with `x₁ = s₁ = 0`, no Newton direction can
reach a positive target, even though the equality map is surjective. -/
theorem lpShort_boundary :
    let z : LPPoint (Fin 2) ℝ := ⟨!₂[0, 3], 1, !₂[0, 1]⟩
    z.x ∈ lpFeasible A 3 ∧ z.y ∈ lpDualFeasible A c ∧ z.s = c - (A).adjoint z.y ∧
      z.x ∉ lpBarrierDomain A 3 ∧ ¬ LPCentral A 3 c 1 z ∧ ¬ ∃ d, LPNewtonDirection A z 1 d := by
  intro z
  have hs : z.s = c - (A).adjoint z.y := by
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ext i
    fin_cases i <;> norm_num [z]
  refine ⟨mem_lpFeasible_iff.mpr ⟨?_, ?_⟩, ?_, hs, fun h => ?_, fun h => ?_, ?_⟩
  · norm_num [z, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  · intro i
    change 0 ≤ z.x i
    fin_cases i <;> norm_num [z]
  · rw [mem_lpDualFeasible_iff, ← hs]
    intro i
    change 0 ≤ z.s i
    fin_cases i <;> norm_num [z]
  · have hx := h.2 0
    norm_num [z] at hx
  · have hx := h.x_pos 0
    norm_num [z] at hx
  · rintro ⟨d, hd⟩
    have he := hd.linearized 0
    norm_num [z] at he

theorem lpShort_nonpositive_parameter {μ : ℝ} (hμ : μ ≤ 0) :
    ¬ LPCentral A 3 c μ z₀ ∧ ¬ LPNeighborhood A 3 c μ z₀ :=
  ⟨fun h => h.param_pos.not_ge hμ, fun h => h.param_pos.not_ge hμ⟩

/-- Without surjectivity, even at a central point the multiplier step need not be unique. -/
theorem lpShort_redundant_equality :
    LPCentral 0 0 c 2 z₀ ∧ ¬ ∃! d, LPNewtonDirection 0 z₀ 2 d := by
  refine ⟨⟨⟨rfl, by simp, lpShort_central.x_pos, lpShort_central.s_pos⟩,
    by simp, by norm_num, lpShort_central.product⟩, fun hu => ?_⟩
  have hd (t : ℝ) : LPNewtonDirection 0 z₀ 2 ⟨0, t, 0⟩ := by
    refine ⟨rfl, by simp, fun i => ?_⟩
    simp [lpShort_central.product]
  exact zero_ne_one (congrArg LPPoint.y (hu.unique (hd 0) (hd 1)))

/-- Empty products would make the central equations vacuous. -/
theorem lpShort_empty_dimension :
    let z : LPPoint (Fin 0) ℝ := ⟨0, 0, 0⟩
    ¬ LPCentral 0 0 0 1 z ∧ ¬ LPNeighborhood 0 0 0 1 z := by
  intro z
  constructor <;> intro h <;> have hn := h.card_pos <;> simp at hn

end Optimlib.Examples

#print axioms Optimlib.LPPoint
#print axioms Optimlib.lpBarrierDomain
#print axioms Optimlib.lpLogBarrier
#print axioms Optimlib.hasDerivAt_lpLogBarrier
#print axioms Optimlib.LPStrictFeasible
#print axioms Optimlib.LPCentral
#print axioms Optimlib.LPStrictFeasible.primal_feasible
#print axioms Optimlib.LPStrictFeasible.dual_feasible
#print axioms Optimlib.LPStrictFeasible.gap_eq_sum
#print axioms Optimlib.LPCentral.gap_eq
#print axioms Optimlib.LPCentral.gap_pos
#print axioms Optimlib.LPCentral.slack_eq_div
#print axioms Optimlib.LPCentral.stationary
#print axioms Optimlib.LPCentral.mem_minimizers
#print axioms Optimlib.LPNewtonDirection
#print axioms Optimlib.LPNewtonDirection.orthogonal
#print axioms Optimlib.existsUnique_lpNewtonDirection
#print axioms Optimlib.LPNeighborhood
#print axioms Optimlib.lpShortRatio
#print axioms Optimlib.lpShortRatio_lower
#print axioms Optimlib.lpShortRatio_pos
#print axioms Optimlib.lpShortRatio_lt_one
#print axioms Optimlib.LPCentral.neighborhood
#print axioms Optimlib.LPNeighborhood.gap_eq
#print axioms Optimlib.LPPoint.shift
#print axioms Optimlib.LPNewtonDirection.product_shift
#print axioms Optimlib.LPNeighborhood.shift
#print axioms Optimlib.lpShortDirection
#print axioms Optimlib.lpShortStep
#print axioms Optimlib.lpShortIterate
#print axioms Optimlib.LPPoint.gap
#print axioms Optimlib.LPNeighborhood.direction
#print axioms Optimlib.LPNeighborhood.step_eq
#print axioms Optimlib.LPNeighborhood.step
#print axioms Optimlib.LPNeighborhood.iterate
#print axioms Optimlib.LPNeighborhood.gap_iterate
#print axioms Optimlib.LPNeighborhood.tendsto_gap
#print axioms Optimlib.LPNeighborhood.gap_le_epsilon
#print axioms Optimlib.Examples.lpShort_surjective
#print axioms Optimlib.Examples.lpShort_central
#print axioms Optimlib.Examples.lpShort_initial
#print axioms Optimlib.Examples.lpShort_stationary
#print axioms Optimlib.Examples.lpShort_step
#print axioms Optimlib.Examples.lpShort_noncentral
#print axioms Optimlib.Examples.lpShort_tolerance
#print axioms Optimlib.Examples.lpShort_outside
#print axioms Optimlib.Examples.lpShort_boundary
#print axioms Optimlib.Examples.lpShort_nonpositive_parameter
#print axioms Optimlib.Examples.lpShort_redundant_equality
#print axioms Optimlib.Examples.lpShort_empty_dimension
