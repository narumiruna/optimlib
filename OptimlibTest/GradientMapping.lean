import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.Examples.GradientMapping

local notation "C" => Ici (0 : ℝ)
local notation "I" => convexIndicator C

theorem projected_identity :
    let r := naturalResidual nonempty_Ici isClosed_Ici (convex_Ici (0 : ℝ))
      (gradient id) (1 / 2) (1 / 4)
    let G := gradientMapping id I (1 / 2) (1 / 4)
    r = 1 / 4 ∧ G = 2 * r ∧ G ≠ r ∧
      proximalGradientStep id I (1 / 2) (1 / 4) = 0 ∧
      G ∈ convexSubdiff (compositeObjective id I) 0 ∧
      1 / 2 * ‖G‖ ^ 2 / 2 ≤ compositeValue id I (1 / 4) - compositeValue id I 0 := by
  intro r G
  have hg := isProperFunction_convexIndicator_iff.mpr (nonempty_Ici (a := (0 : ℝ)))
  have hgc := convex_realEpigraph_convexIndicator (convex_Ici (0 : ℝ))
  have hgl : LowerSemicontinuous I := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Ici.prod isClosed_Ici
  have hc : ConvexOn ℝ univ (id : ℝ → ℝ) := convexOn_id convex_univ
  have hgrad (z : ℝ) : gradient id z = 1 := (hasDerivAt_id z).hasGradientAt'.gradient
  have hlip : LipschitzWith 0 (gradient (id : ℝ → ℝ)) := by
    rw [show gradient (id : ℝ → ℝ) = fun _ => 1 from funext hgrad]
    exact LipschitzWith.const _
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hx : (1 / 4 : ℝ) ∈ effectiveDomain I := by norm_num
  have hp : metricProjection nonempty_Ici isClosed_Ici (convex_Ici (0 : ℝ))
      (1 / 4 - (1 / 2 : ℝ) • gradient id (1 / 4)) = 0 := by
    rw [metricProjection_eq_iff]
    refine ⟨by simp, fun y hy => ?_⟩
    norm_num [hgrad, Real.inner_apply]
    exact hy
  have hr : r = 1 / 4 := by
    unfold r
    rw [naturalResidual, viStep, hp, sub_zero]
  have hG : G = 2 * r := by
    unfold G r
    rw [gradientMapping_convexIndicator nonempty_Ici isClosed_Ici (convex_Ici _) ht]
    norm_num
  have hs : proximalGradientStep id I (1 / 2) (1 / 4) = 0 := by
    rw [proximalGradientStep,
      prox_convexIndicator_eq_iff nonempty_Ici isClosed_Ici (convex_Ici _) ht,
      mem_minimizers_halfSquaredDist_iff (convex_Ici _),
      ← metricProjection_eq_iff nonempty_Ici isClosed_Ici (convex_Ici _)]
    exact hp
  refine ⟨hr, hG, by rw [hG, hr]; norm_num, hs, ?_, ?_⟩
  · have h := gradientMapping_mem_convexSubdiff_compositeObjective hc differentiable_id
      hg hgc hgl ht (1 / 4)
    rwa [hs, hgrad, hgrad, add_sub_cancel_right] at h
  · have h := gradientMapping_descent hc differentiable_id hlip hg hgc hgl ht (by simp) hx
    rwa [hs] at h

theorem infeasible_point :
    (-1 : ℝ) ∉ effectiveDomain (compositeObjective id I) ∧
      compositeObjective id I (-1) = ⊤ ∧
      compositeObjective id I (-1) ≠ ↑(compositeValue id I (-1)) := by
  have h : compositeObjective id I (-1) = ⊤ := by
    rw [compositeObjective, convexIndicator_of_notMem (by norm_num), EReal.coe_add_top]
  exact ⟨by norm_num, h, by rw [h]; exact (EReal.coe_ne_top _).symm⟩

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "F" => (fun x : E => x 0 ^ 2 / 2)
local notation "Z" => (fun _ : E => (0 : EReal))

private theorem rankOne_gradient (x : E) : HasGradientAt F !₂[x 0, 0] x := by
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (A x) (A x) := by
    refine ((hasDerivAt_pow 2 (A x)).div_const 2).congr_deriv ?_
    norm_num
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.comp_hasFDerivAt x A.hasFDerivAt using 1
  · rfl
  ext y
  change ⟪(!₂[x 0, 0] : E), y⟫ = x 0 * y 0
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem rankOne_mapping (x : E) : gradientMapping F Z (1 / 2) x = !₂[x 0, 0] := by
  rw [gradientMapping_zero (by norm_num), (rankOne_gradient x).gradient]

theorem rankOne_orbit :
    let x := fun n : ℕ => (!₂[(1 / 2) ^ n, 1] : E)
    let S := minimizers (compositeValue F Z) (effectiveDomain Z)
    S = {p : E | p 0 = 0} ∧
      (∀ n, x (n + 1) = proximalGradientStep F Z (1 / 2) (x n)) ∧
      Summable (fun n : ℕ => ‖x (n + 1) - x n‖ ^ 2) ∧
      Tendsto x atTop (𝓝 !₂[0, 1]) ∧ (0 : E) ∈ S ∧ ¬ Tendsto x atTop (𝓝 0) := by
  intro x S
  have hd : Differentiable ℝ F := fun y => (rankOne_gradient y).differentiableAt
  have hc : ConvexOn ℝ univ F := by
    apply (convexOn_iff_gradient_monotone isOpen_univ convex_univ hd.differentiableOn).mpr
    intro a _ b _
    rw [(rankOne_gradient a).gradient, (rankOne_gradient b).gradient]
    simpa [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, sq] using sq_nonneg (a 0 - b 0)
  have hlip : LipschitzWith 1 (gradient F) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
    rw [(rankOne_gradient a).gradient, (rankOne_gradient b).gradient, NNReal.coe_one, one_mul]
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using
      PiLp.norm_apply_le (a - b) 0
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hs : S = {p : E | p 0 = 0} := by
    ext p
    unfold S
    rw [← gradientMapping_eq_zero_iff hc hd (isProperFunction_zero E) (convex_realEpigraph_zero E)
      lowerSemicontinuous_const ht, rankOne_mapping, mem_ofPred_eq]
    refine ⟨fun h => congrArg (fun v : E => v 0) h, fun h => ?_⟩
    ext j
    fin_cases j <;> simp [h]
  have hp : (0 : E) ∈ S := by rw [hs]; rfl
  have hstep (n : ℕ) : x (n + 1) = proximalGradientStep F Z (1 / 2) (x n) := by
    rw [proximalGradientStep, prox_zero ht, (rankOne_gradient _).gradient]
    ext j
    fin_cases j <;> norm_num [x, pow_succ]
    ring
  have hsum := proximalGradient_summable_increment_sq hc hd hlip (isProperFunction_zero E)
    (convex_realEpigraph_zero E) lowerSemicontinuous_const ht (by norm_num) ⟨0, hp⟩ hstep
  obtain ⟨q, hq, h⟩ := proximalGradient_tendsto hc hd hlip (isProperFunction_zero E)
    (convex_realEpigraph_zero E) lowerSemicontinuous_const ht (by norm_num) ⟨0, hp⟩ hstep
  change q ∈ S at hq
  rw [hs, mem_ofPred_eq] at hq
  have hq' : q 1 = 1 := by
    have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.tendsto q).comp h
    exact tendsto_nhds_unique h1 (tendsto_const_nhds (x := (1 : ℝ)))
  have he : q = !₂[0, 1] := by
    ext j
    fin_cases j <;> simp [hq, hq']
  rw [he] at h
  refine ⟨hs, hstep, hsum, h, hp, fun h0 => ?_⟩
  simpa using congrArg (fun v : E => v 1) (tendsto_nhds_unique h h0)

end Optimlib.Examples.GradientMapping

#print axioms Optimlib.compositeObjective
#print axioms Optimlib.effectiveDomain_compositeObjective
#print axioms Optimlib.isProperFunction_compositeObjective
#print axioms Optimlib.compositeObjective_eq_coe_compositeValue
#print axioms Optimlib.toReal_compositeObjective
#print axioms Optimlib.isMinOn_compositeObjective_iff
#print axioms Optimlib.argmin_compositeObjective
#print axioms Optimlib.lowerSemicontinuous_compositeObjective
#print axioms Optimlib.convex_realEpigraph_compositeObjective
#print axioms Optimlib.mem_convexSubdiff_compositeObjective_iff
#print axioms Optimlib.proximalGradientStep
#print axioms Optimlib.gradientMapping
#print axioms Optimlib.proximalGradientStep_mem
#print axioms Optimlib.sub_proximalGradientStep_eq_smul_gradientMapping
#print axioms Optimlib.gradientMapping_sub_gradient_mem_convexSubdiff
#print axioms Optimlib.gradientMapping_mem_convexSubdiff_compositeObjective
#print axioms Optimlib.gradientMapping_eq_zero_iff_fixedPoint
#print axioms Optimlib.proximalGradientStep_eq_self_iff
#print axioms Optimlib.gradientMapping_eq_zero_iff
#print axioms Optimlib.gradientMapping_descent
#print axioms Optimlib.gradientMapping_descent_compositeObjective
#print axioms Optimlib.gradientMapping_zero
#print axioms Optimlib.gradientMapping_convexIndicator
#print axioms Optimlib.isAveraged_proximalGradientStep
#print axioms Optimlib.norm_gradientMapping_add_gradient_sub_le
#print axioms Optimlib.proximalGradient_summable_increment_sq
#print axioms Optimlib.proximalGradient_tendsto
#print axioms Optimlib.Examples.GradientMapping.projected_identity
#print axioms Optimlib.Examples.GradientMapping.infeasible_point
#print axioms Optimlib.Examples.GradientMapping.rankOne_gradient
#print axioms Optimlib.Examples.GradientMapping.rankOne_mapping
#print axioms Optimlib.Examples.GradientMapping.rankOne_orbit
