import Optimlib

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.LassoIdentification

noncomputable section

local notation "V" => EuclideanSpace ℝ (Fin 3)

private def B : V →L[ℝ] V := ContinuousLinearMap.id ℝ V
private def b : V := !₂[2, -2, 0]
private def p : V := !₂[1, -1, 0]
private def w : V := !₂[1, -1, 1 / 8]
private def t : ℝ := 1 / 16
private def x (k : ℕ) : V := (proximalGradientStep (lassoSmooth B b) (lassoPenalty 1) t)^[k] w

private theorem ht : 0 < t := by norm_num [t]

private theorem step (k : ℕ) :
    x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty 1) t (x k) :=
  Function.iterate_succ_apply' _ _ _

theorem strict_optimum :
    IsMinOn (lassoObjective B b 1) Set.univ p ∧
      IsPartlySmoothAt (lassoPenalty 1) (lassoManifold p) p ∧
      -gradient (lassoSmooth B b) p ∈ intrinsicInterior ℝ (convexSubdiff (lassoPenalty 1) p) := by
  have hp : IsMinOn (lassoObjective B b 1) Set.univ p := by
    rw [lasso_minimizer_iff B b zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro j
    fin_cases j <;> norm_num [B, b, p, ContinuousLinearMap.adjoint_id]
  refine ⟨hp, isPartlySmoothAt_lassoPenalty zero_lt_one p,
    (lasso_nondegenerate_iff B b zero_lt_one hp).mpr fun j => ?_⟩
  fin_cases j <;> norm_num [B, b, p, ContinuousLinearMap.adjoint_id]

theorem three_signs :
    Tendsto x atTop (𝓝 p) ∧ ∃ N, ∀ k ≥ N, Function.support (x k).ofLp = {0, 1} ∧
      Real.sign (x k 0) = 1 ∧ Real.sign (x k 1) = -1 ∧ x k 2 = 0 := by
  obtain ⟨hp, _, hu⟩ := strict_optimum
  have hLt : ‖B‖ ^ 2 * t ≤ 1 := by norm_num [B, t, ContinuousLinearMap.norm_id]
  obtain ⟨q, hq, hx⟩ := lasso_proximalGradient_tendsto B b zero_lt_one ht hLt step
  have he : B q - b = B p - b := (lasso_dual_optimal_iff B b zero_lt_one hp).mp
    ((lasso_dual_optimal_iff B b zero_lt_one hq).mpr rfl)
  have hqp : q = p := sub_left_injective he
  subst q
  refine ⟨hx, eventually_atTop.mp ?_⟩
  have hstrict := (lasso_nondegenerate_iff B b zero_lt_one hp).mp hu
  filter_upwards [lasso_identifies B b zero_lt_one ht step hp hx hstrict] with k hk
  refine ⟨(support_eq_of_mem_lassoManifold hk).trans ?_, (hk 0).trans ?_, (hk 1).trans ?_,
    (zero_iff_of_mem_lassoManifold hk 2).mpr ?_⟩
  · ext j
    fin_cases j <;> norm_num [p, Function.mem_support]
  · norm_num [p]
  · norm_num [p, Real.sign_neg]
  · norm_num [p]

private theorem first_step : 0 < x 1 2 := by
  have h := gradientMapping_sub_gradient_mem_convexSubdiff (f := lassoSmooth B b)
    (isProperFunction_lassoPenalty (Fin 3) 1) (convex_realEpigraph_lassoPenalty _ zero_le_one)
    (lowerSemicontinuous_lassoPenalty _ _) ht (x 0)
  rw [gradientMapping, ← step 0, (hasGradientAt_lassoSmooth B b (x 0)).gradient] at h
  have hle := (abs_le.mp (((mem_convexSubdiff_lassoPenalty_iff zero_lt_one).mp h 2).1)).2
  rw [show x 0 = w from rfl] at hle
  norm_num [w, b, B, t, ContinuousLinearMap.adjoint_id] at hle
  linarith

theorem screen_before_identification :
    let y := lassoScaledResidual B b 1 (x 0)
    let c := B (EuclideanSpace.single 2 1)
    VectorNorm.linfty (Fin 3) (B.adjoint y) ≤ 1 ∧ lassoGap B b 1 (x 0) y = 9 / 64 ∧
      |⟪c, y⟫| + ‖c‖ * Real.sqrt (2 * lassoGap B b 1 (x 0) y) < 1 ∧
      (∀ q, IsMinOn (lassoObjective B b 1) Set.univ q → q 2 = 0) ∧
      ¬ IsMinOn (lassoObjective B b 1) Set.univ (x 0) ∧ x 0 2 = 1 / 8 ∧ 0 < x 1 2 ∧
      ∀ᶠ k in atTop, x k 2 = 0 := by
  intro y c
  have hfeas := lassoScaledResidual_feasible B b zero_lt_one (x 0)
  have hres : VectorNorm.linfty (Fin 3) (B.adjoint (B (x 0) - b)) ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (x := (B.adjoint (B (x 0) - b)).ofLp) zero_le_one).mpr
    intro j
    fin_cases j <;> norm_num [x, w, B, b, ContinuousLinearMap.adjoint_id]
  have hy : y = B (x 0) - b := by
    unfold y lassoScaledResidual
    rw [div_one, max_eq_left hres, inv_one, one_smul]
  have hg : lassoGap B b 1 (x 0) y = 9 / 64 := by
    have h₁ : VectorNorm.l1 (Fin 3) (x 0) = 17 / 8 := by
      change (∑ i, |x 0 i|) = 17 / 8
      norm_num [x, w, Fin.sum_univ_three]
    rw [lassoGap, lassoObjective, h₁, hy]
    norm_num [x, w, B, b, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs,
      PiLp.inner_apply, Real.inner_apply]
  have hs : |⟪c, y⟫| + ‖c‖ * Real.sqrt (2 * lassoGap B b 1 (x 0) y) < 1 := by
    have hc : ‖c‖ = 1 := by norm_num [c, B]
    have he : |⟪c, y⟫| = 1 / 8 := by
      rw [hy]
      norm_num [c, x, w, B, b, EuclideanSpace.inner_single_left]
    rw [hg, hc, he, one_mul, ← lt_sub_iff_add_lt', Real.sqrt_lt' (by norm_num)]
    norm_num
  have hzero (q : V) := lasso_gap_safe B b (p := q) zero_lt_one (x 0) hfeas 2 hs
  obtain ⟨N, hN⟩ := three_signs.2
  refine ⟨hfeas, hg, hs, hzero, fun h => ?_, rfl, first_step, eventually_atTop.mpr
    ⟨N, fun k hk => (hN k hk).2.2.2⟩⟩
  have hz := hzero (x 0) h
  norm_num [x, w] at hz

theorem boundary_correlation :
    let b' : V := !₂[2, -2, 1]
    IsMinOn (lassoObjective B b' 1) Set.univ p ∧ p 2 = 0 ∧ |B.adjoint (B p - b') 2| = 1 ∧
      -gradient (lassoSmooth B b') p ∉ intrinsicInterior ℝ (convexSubdiff (lassoPenalty 1) p) := by
  intro b'
  have hp : IsMinOn (lassoObjective B b' 1) Set.univ p := by
    rw [lasso_minimizer_iff B b' zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro j
    fin_cases j <;> norm_num [B, b', p, ContinuousLinearMap.adjoint_id]
  have he : |B.adjoint (B p - b') 2| = 1 := by norm_num [B, b', p, ContinuousLinearMap.adjoint_id]
  exact ⟨hp, rfl, he, fun h => he.not_lt ((lasso_nondegenerate_iff B b' zero_lt_one hp).mp h 2 rfl)⟩

end

end Optimlib.Examples.LassoIdentification

#print axioms Optimlib.lassoManifold
#print axioms Optimlib.zero_iff_of_mem_lassoManifold
#print axioms Optimlib.support_eq_of_mem_lassoManifold
#print axioms Optimlib.lassoTangent
#print axioms Optimlib.mem_lassoTangent_iff
#print axioms Optimlib.mem_lassoTangent_orthogonal_iff
#print axioms Optimlib.eventually_mem_lassoManifold_iff
#print axioms Optimlib.vectorSpan_convexSubdiff_lassoPenalty
#print axioms Optimlib.mem_intrinsicInterior_convexSubdiff_lassoPenalty_iff
#print axioms Optimlib.convexSubdiff_lassoPenalty_eq_of_mem_lassoManifold
#print axioms Optimlib.isPartlySmoothAt_lassoPenalty
#print axioms Optimlib.lasso_nondegenerate_iff
#print axioms Optimlib.lasso_proximalGradient_tendsto
#print axioms Optimlib.lasso_identifies
#print axioms Optimlib.Examples.LassoIdentification.strict_optimum
#print axioms Optimlib.Examples.LassoIdentification.three_signs
#print axioms Optimlib.Examples.LassoIdentification.screen_before_identification
#print axioms Optimlib.Examples.LassoIdentification.boundary_correlation
