import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.GapSafe

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K] (B : EuclideanSpace ℝ ι →L[ℝ] K) {r : ℝ}

theorem zero_residual (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    let y := lassoScaledResidual B (B w) r w
    y = 0 ∧ fenchelDual (lassoPenalty r) (lassoLoss (B w)) B.toLinearMap y ≠ ⊥ ∧
      fenchelGap (lassoPenalty r) (lassoLoss (B w)) B.toLinearMap w y = lassoPenalty r w := by
  intro y
  have hy : y = 0 := by simp [y, lassoScaledResidual]
  have hfeas := lassoScaledResidual_feasible B (B w) hr w
  refine ⟨hy, (lasso_dual_feasible_iff B (B w) hr y).mpr hfeas, ?_⟩
  rw [lasso_gap_eq B (B w) (y := y) hr w hfeas, hy]
  simp [lassoGap, lassoObjective, lassoPenalty]

theorem zero_column [DecidableEq ι] (b : K) (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (j : ι) (hj : B (EuclideanSpace.single j 1) = 0) :
    (∃ p, IsMinOn (lassoObjective B b r) univ p) ∧
      ∀ p, IsMinOn (lassoObjective B b r) univ p → p j = 0 := by
  refine ⟨exists_lasso_minimizer B b hr, fun _ =>
    lasso_gap_safe B b hr w (lassoScaledResidual_feasible B b hr w) j ?_⟩
  simpa [hj] using hr

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def repeated : Plane →L[ℝ] ℝ :=
  EuclideanSpace.proj 0 + EuclideanSpace.proj 1

private theorem repeated_apply (w : Plane) : repeated w = w 0 + w 1 := rfl

private theorem repeated_column (j : Fin 2) : repeated (EuclideanSpace.single j 1) = 1 := by
  fin_cases j <;> norm_num [repeated_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem repeated_adjoint (t : ℝ) (j : Fin 2) : repeated.adjoint t j = t := by
  have h := repeated.adjoint_inner_right (EuclideanSpace.single j 1) t
  simpa only [repeated_column, Real.inner_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul] using h

private theorem repeated_norm (t : ℝ) : VectorNorm.linfty (Fin 2) (repeated.adjoint t) = |t| := by
  change ‖(repeated.adjoint t).ofLp‖ = |t|
  rw [funext (repeated_adjoint t), pi_norm_const, Real.norm_eq_abs]

private theorem repeated_min (i : Fin 2) :
    IsMinOn (lassoObjective repeated 2 1) univ (EuclideanSpace.single i 1) := by
  rw [lasso_minimizer_iff repeated 2 zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one,
    repeated_column]
  intro j
  rw [PiLp.neg_apply, repeated_adjoint, EuclideanSpace.single, PiLp.single_apply]
  split <;> norm_num

theorem repeated_columns :
    let p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let q := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    p ≠ q ∧ repeated p = repeated q ∧ IsMinOn (lassoObjective repeated 2 1) univ p ∧
      IsMinOn (lassoObjective repeated 2 1) univ q ∧
      ∀ y, IsMaxOn (fenchelDual (lassoPenalty 1) (lassoLoss 2) repeated.toLinearMap) univ y ↔
        y = -1 := by
  intro p q
  refine ⟨?_, (repeated_column 0).trans (repeated_column 1).symm, repeated_min 0, repeated_min 1,
    fun y => ?_⟩
  · intro h
    have h0 := congrArg (fun w : Plane => w 0) h
    norm_num [p, q, EuclideanSpace.single, PiLp.single_apply] at h0
  · rw [lasso_dual_optimal_iff repeated 2 zero_lt_one (repeated_min 0), repeated_column]
    norm_num

theorem scaling_restores_feasibility :
    let Δ := fenchelGap (lassoPenalty 1) (lassoLoss 2) repeated.toLinearMap 0
    let y := lassoScaledResidual repeated 2 1 0
    Δ (-2) = ⊤ ∧ y = -1 ∧ Δ y = ↑(1 / 2 : ℝ) := by
  intro Δ y
  have hy : y = -1 := by norm_num [y, lassoScaledResidual, repeated_norm, max_def]
  refine ⟨lasso_gap_eq_top repeated 2 zero_lt_one 0 ?_, hy, ?_⟩
  · norm_num [repeated_norm]
  · unfold Δ
    rw [lasso_gap_eq repeated 2 (y := y) zero_lt_one 0
      (lassoScaledResidual_feasible repeated 2 zero_lt_one 0), hy]
    norm_num [lassoGap, lassoObjective, Real.inner_apply, Real.norm_eq_abs]

theorem screen_both_before_optimality :
    let w : Plane := !₂[1 / 8, 0]
    let y := lassoScaledResidual repeated (9 / 8) 2 w
    let P := lassoObjective repeated (9 / 8) 2
    y = -1 ∧ lassoGap repeated (9 / 8) 2 w y = 1 / 8 ∧ ¬ IsMinOn P univ w ∧
      ∀ p, IsMinOn P univ p → ∀ j, p j = 0 := by
  intro w y P
  have hy : y = -1 := by
    norm_num [y, w, lassoScaledResidual, repeated_norm, repeated_apply, max_def]
  have hg : lassoGap repeated (9 / 8) 2 w y = 1 / 8 := by
    have h₁ : VectorNorm.l1 (Fin 2) w = 1 / 8 := by
      change (∑ j, |w j|) = 1 / 8
      norm_num [w, Fin.sum_univ_two]
    rw [lassoGap, lassoObjective, h₁, hy]
    norm_num [w, repeated_apply, Real.inner_apply, Real.norm_eq_abs]
  have hr : (0 : ℝ) < 2 := by norm_num
  have hs (p : Plane) (hp : IsMinOn P univ p) (j : Fin 2) : p j = 0 := by
    apply lasso_gap_safe repeated (9 / 8) (y := y) hr w
      (lassoScaledResidual_feasible repeated (9 / 8) hr w) j _ hp
    rw [repeated_column, hg, hy, Real.inner_apply, one_mul, abs_neg, abs_one, norm_one, one_mul,
      ← lt_sub_iff_add_lt', Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2 - 1)]
    norm_num
  refine ⟨hy, hg, fun hw => ?_, hs⟩
  have h := hs w hw 0
  norm_num [w] at h

theorem sharp_dual_distance :
    let P := lassoObjective repeated 1 1
    IsMinOn P univ 0 ∧ lassoGap repeated 1 1 0 0 = 1 / 2 ∧
      ‖(0 : ℝ) - (repeated 0 - 1)‖ = Real.sqrt (2 * lassoGap repeated 1 1 0 0) := by
  intro P
  have hp : IsMinOn P univ 0 := by
    rw [lasso_minimizer_iff repeated 1 zero_lt_one,
      mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro j
    norm_num [repeated_adjoint]
  have hg : lassoGap repeated 1 1 0 0 = 1 / 2 := by norm_num [lassoGap, lassoObjective]
  have hy : VectorNorm.linfty (Fin 2) (repeated.adjoint 0) ≤ 1 := by simp
  refine ⟨hp, hg, le_antisymm (lasso_dual_distance_le repeated 1 zero_lt_one 0 hy hp) ?_⟩
  norm_num [hg]

private abbrev Line := EuclideanSpace ℝ (Fin 1)

theorem equality_not_safe :
    let B := ContinuousLinearMap.id ℝ Line
    let b : Line := !₂[2]
    let w : Line := !₂[1]
    let y : Line := !₂[-1]
    let c := B (EuclideanSpace.single 0 1)
    let score := |⟪c, y⟫| + ‖c‖ * Real.sqrt (2 * lassoGap B b 1 w y)
    IsMinOn (lassoObjective B b 1) univ w ∧ VectorNorm.linfty (Fin 1) (B.adjoint y) ≤ 1 ∧
      fenchelGap (lassoPenalty 1) (lassoLoss b) B.toLinearMap w y = 0 ∧
      score = 1 ∧ w 0 ≠ 0 ∧
      ¬ (score ≤ 1 → ∀ p, IsMinOn (lassoObjective B b 1) univ p → p 0 = 0) := by
  intro B b w y c score
  have hp : IsMinOn (lassoObjective B b 1) univ w := by
    rw [lasso_minimizer_iff B b zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro i
    fin_cases i
    norm_num [B, b, w, ContinuousLinearMap.adjoint_id]
  have hy : VectorNorm.linfty (Fin 1) (B.adjoint y) ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (x := (B.adjoint y).ofLp) zero_le_one).mpr
    intro i
    fin_cases i
    norm_num [B, y, ContinuousLinearMap.adjoint_id]
  have hg : lassoGap B b 1 w y = 0 := by
    have h₁ : VectorNorm.l1 (Fin 1) w = 1 := by
      change (∑ i, |w i|) = 1
      norm_num [w]
    rw [lassoGap, lassoObjective, h₁]
    norm_num [B, w, y, b, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Real.inner_apply,
      Real.norm_eq_abs]
  have he : score = 1 := by norm_num [score, c, B, y, EuclideanSpace.inner_single_left, hg]
  have hn : w 0 ≠ 0 := by norm_num [w]
  refine ⟨hp, hy, ?_, he, hn, fun h => hn (h he.le w hp)⟩
  rw [lasso_gap_eq B b zero_lt_one w hy, hg, EReal.coe_zero]

end Optimlib.Examples.GapSafe

#print axioms Optimlib.lassoPenalty
#print axioms Optimlib.isProperFunction_lassoPenalty
#print axioms Optimlib.lowerSemicontinuous_lassoPenalty
#print axioms Optimlib.convex_realEpigraph_lassoPenalty
#print axioms Optimlib.fenchelConjugate_lassoPenalty
#print axioms Optimlib.mem_convexSubdiff_lassoPenalty_iff
#print axioms Optimlib.lassoLoss
#print axioms Optimlib.isProperFunction_lassoLoss
#print axioms Optimlib.lowerSemicontinuous_lassoLoss
#print axioms Optimlib.isStronglyConvex_lassoLoss
#print axioms Optimlib.convex_realEpigraph_lassoLoss
#print axioms Optimlib.fenchelConjugate_lassoLoss
#print axioms Optimlib.isStronglyConvex_fenchelConjugate_lassoLoss
#print axioms Optimlib.fenchelYoungGap_lassoLoss
#print axioms Optimlib.mem_convexSubdiff_lassoLoss_iff
#print axioms Optimlib.lassoObjective
#print axioms Optimlib.exists_lasso_minimizer
#print axioms Optimlib.lassoObjective_coe
#print axioms Optimlib.lassoGap
#print axioms Optimlib.lasso_dual_eq
#print axioms Optimlib.lasso_dual_feasible_iff
#print axioms Optimlib.lasso_gap_eq
#print axioms Optimlib.lasso_gap_eq_top
#print axioms Optimlib.lasso_minimizer_iff
#print axioms Optimlib.lasso_dual_eq_objective
#print axioms Optimlib.lasso_dual_optimal_iff
#print axioms Optimlib.existsUnique_lasso_dual
#print axioms Optimlib.quadratic_le_lassoGap
#print axioms Optimlib.lasso_dual_distance_le
#print axioms Optimlib.lassoScaledResidual
#print axioms Optimlib.lassoScaledResidual_feasible
#print axioms Optimlib.lasso_gap_safe
#print axioms Optimlib.Examples.GapSafe.zero_residual
#print axioms Optimlib.Examples.GapSafe.zero_column
#print axioms Optimlib.Examples.GapSafe.repeated_columns
#print axioms Optimlib.Examples.GapSafe.scaling_restores_feasibility
#print axioms Optimlib.Examples.GapSafe.screen_both_before_optimality
#print axioms Optimlib.Examples.GapSafe.sharp_dual_distance
#print axioms Optimlib.Examples.GapSafe.equality_not_safe
