import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SparseProx

theorem lasso_nonunit_thresholds :
    let z : EuclideanSpace ℝ (Fin 5) := !₂[7, -7, 0, 6, -6]
    let w := prox (lassoPenalty 3) 2 z
    w = !₂[1, -1, 0, 0, 0] ∧ w 0 ≠ softThreshold 3 (z 0) := by
  intro z w
  have hw (j : Fin 5) := prox_lassoPenalty (by norm_num : (0 : ℝ) < 3) zero_lt_two z j
  refine ⟨PiLp.ext fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [w, hw, z, softThreshold]
  · norm_num [w, hw, z, softThreshold]

theorem elasticNet_nonunit_order :
    let z : EuclideanSpace ℝ (Fin 2) := !₂[12, -12]
    let w := prox (elasticNetPenalty 3 1) 2 z
    w = !₂[2, -2] ∧ w 0 ≠ softThreshold (2 * 3) (z 0 / (1 + 2 * 1)) ∧
      w 0 ≠ softThreshold 3 (z 0) / (1 + 2 * 1) := by
  intro z w
  have hw (j : Fin 2) := prox_elasticNetPenalty (by norm_num : (0 : ℝ) < 3) zero_le_one
    zero_lt_two z j
  refine ⟨PiLp.ext fun j => ?_, ?_⟩
  · fin_cases j <;> norm_num [w, hw, z, softThreshold]
  · norm_num [w, hw, z, softThreshold]

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def B : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

private theorem B_apply (w : Plane) : B w = w 0 + w 1 := rfl

private theorem B_adjoint (y : ℝ) (j : Fin 2) : B.adjoint y j = y := by
  have h := B.adjoint_inner_right (EuclideanSpace.single j 1) y
  have hc : B (EuclideanSpace.single j 1) = 1 := by
    fin_cases j <;> norm_num [B_apply, EuclideanSpace.single, PiLp.single_apply]
  simpa only [hc, EuclideanSpace.inner_single_left, Real.inner_apply, map_one, one_mul] using h

private theorem half_pos : 0 < (1 / 2 : ℝ) := by norm_num

theorem repeated_lasso :
    let f := lassoSmooth B 3
    let p : Plane := !₂[1, 1]
    proximalGradientStep f (lassoPenalty 1) (1 / 2) 0 = p ∧
      gradientMapping f (lassoPenalty 1) (1 / 2) 0 ≠ 0 ∧
      gradientMapping f (lassoPenalty 1) (1 / 2) p = 0 ∧
      ¬ ∃! w, w ∈ minimizers (compositeValue f (elasticNetPenalty 1 0))
        (effectiveDomain (elasticNetPenalty 1 0)) := by
  intro f p
  let q : Plane := !₂[2, 0]
  have hp : -(B.adjoint (B p - 3)) ∈ convexSubdiff (lassoPenalty 1) p := by
    rw [mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro j
    fin_cases j <;> norm_num [B_adjoint, B_apply, p]
  refine ⟨PiLp.ext fun j => ?_, ?_, (gradientMapping_lasso_eq_zero_iff B 3 zero_lt_one
    half_pos p).mpr hp, ?_⟩
  · unfold f
    rw [proximalGradientStep_lasso B 3 zero_lt_one half_pos]
    fin_cases j <;> norm_num [p, B_adjoint, softThreshold]
  · intro h
    have h0 := (gradientMapping_lasso_eq_zero_iff B 3 zero_lt_one half_pos 0).mp h
    have hb := ((mem_convexSubdiff_lassoPenalty_iff zero_lt_one).mp h0 0).1
    norm_num [B_adjoint] at hb
  · rw [elasticNetPenalty_zero]
    intro h
    have hmin (w : Plane) := (mem_minimizers_lassoSmooth_iff B 3 1 w).trans
      (lasso_minimizer_iff B 3 zero_lt_one)
    have hq : -(B.adjoint (B q - 3)) ∈ convexSubdiff (lassoPenalty 1) q := by
      rw [mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
      intro j
      fin_cases j <;> norm_num [B_adjoint, B_apply, q]
    have he := h.unique ((hmin p).mpr hp) ((hmin q).mpr hq)
    have := congrArg (fun w : Plane => w 0) he
    norm_num [p, q] at this

theorem repeated_elasticNet :
    let f := lassoSmooth B 3
    let g := elasticNetPenalty (ι := Fin 2) 1 2
    let p : Plane := !₂[1 / 2, 1 / 2]
    proximalGradientStep f g (1 / 2) 0 = p ∧
      minimizers (compositeValue f g) (effectiveDomain g) = {p} ∧
      HasCompositeQuadraticGrowth f g p 2 4 ∧ ¬ HasCompositeQuadraticGrowth f g p 3 4 := by
  intro f g p
  have hstep (w : Plane) (j : Fin 2) :
      proximalGradientStep f g (1 / 2) w j =
        softThreshold (1 / 2) (w j - 1 / 2 * (B w - 3)) / 2 := by
    unfold f g
    rw [proximalGradientStep, prox_elasticNetPenalty zero_lt_one zero_le_two half_pos,
      (hasGradientAt_lassoSmooth B 3 w).gradient, PiLp.sub_apply, PiLp.smul_apply, B_adjoint]
    norm_num
  have hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
    apply (proximalGradientStep_eq_self_iff (convexOn_lassoSmooth B 3)
      (differentiable_lassoSmooth B 3) (isProperFunction_elasticNetPenalty (Fin 2) 1 2)
      (convex_realEpigraph_elasticNetPenalty (Fin 2) zero_le_one zero_le_two)
      (lowerSemicontinuous_elasticNetPenalty (Fin 2) 1 2) half_pos p).mp
    apply PiLp.ext
    intro j
    rw [hstep]
    fin_cases j <;> norm_num [p, B_apply, softThreshold]
  have hs : minimizers (compositeValue f g) (effectiveDomain g) = {p} :=
    eq_singleton_iff_unique_mem.mpr ⟨hp, fun _ hw =>
      (existsUnique_elasticNet_minimizer B 3 zero_lt_one zero_lt_two).unique hw hp⟩
  refine ⟨PiLp.ext fun j => ?_, hs,
    hasCompositeQuadraticGrowth_elasticNet B 3 zero_lt_one zero_lt_two hp 4, ?_⟩
  · rw [hstep]
    fin_cases j <;> norm_num [p, softThreshold]
  · let q : Plane := !₂[1, 0]
    have hqv : compositeValue f g q = 4 := by
      have hq : VectorNorm.l1 (Fin 2) q = 1 := by
        change (∑ j, |q j|) = 1
        norm_num [q]
      norm_num [f, g, compositeValue, lassoSmooth, elasticNetPenalty, hq, B_apply, q,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    have hpv : compositeValue f g p = 7 / 2 := by
      have hp' : VectorNorm.l1 (Fin 2) p = 1 := by
        change (∑ j, |p j|) = 1
        norm_num [p]
      norm_num [f, g, compositeValue, lassoSmooth, elasticNetPenalty, hp', B_apply, p,
        EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]
    intro h
    have hle := h.2 q ⟨EReal.coe_ne_top _, hqv.le⟩
    rw [hs, Metric.infDist_singleton, dist_eq_norm, hqv, hpv] at hle
    norm_num [p, q, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs] at hle

end Optimlib.Examples.SparseProx

#print axioms Optimlib.prox_lassoPenalty
#print axioms Optimlib.proximalGradientStep_lasso
#print axioms Optimlib.gradientMapping_lasso_eq_zero_iff
#print axioms Optimlib.elasticNetPenalty
#print axioms Optimlib.elasticNetPenalty_zero
#print axioms Optimlib.isProperFunction_elasticNetPenalty
#print axioms Optimlib.lowerSemicontinuous_elasticNetPenalty
#print axioms Optimlib.convex_realEpigraph_elasticNetPenalty
#print axioms Optimlib.prox_elasticNetPenalty
#print axioms Optimlib.isStronglyConvex_elasticNet
#print axioms Optimlib.exists_elasticNet_minimizer
#print axioms Optimlib.elasticNet_quadratic_le_gap
#print axioms Optimlib.existsUnique_elasticNet_minimizer
#print axioms Optimlib.hasCompositeQuadraticGrowth_elasticNet
#print axioms Optimlib.Examples.SparseProx.lasso_nonunit_thresholds
#print axioms Optimlib.Examples.SparseProx.elasticNet_nonunit_order
#print axioms Optimlib.Examples.SparseProx.repeated_lasso
#print axioms Optimlib.Examples.SparseProx.repeated_elasticNet
