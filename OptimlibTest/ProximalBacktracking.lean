import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.Examples.ProximalBacktracking

local notation "Q" => (fun z : ℝ => 2 * z ^ 2)
local notation "Z" => (fun _ : ℝ => (0 : EReal))

private theorem quadratic_gradient (z : ℝ) : HasGradientAt Q (4 * z) z := by
  apply HasDerivAt.hasGradientAt'
  refine ((hasDerivAt_pow 2 z).const_mul 2).congr_deriv ?_
  norm_num
  ring

private theorem quadratic_lipschitz : LipschitzWith 4 (gradient Q) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
  rw [(quadratic_gradient a).gradient, (quadratic_gradient b).gradient, ← mul_sub, norm_mul]
  norm_num

theorem quadratic_two_rejections :
    ¬ ProximalModelAccepts Q Z 1 1 ∧ ¬ ProximalModelAccepts Q Z 1 2 ∧
      ProximalBacktrackingStep Q Z 2 1 1 2 4 0 ∧ proximalRejectionLimit 2 1 4 = 2 := by
  have h1 : ¬ ProximalModelAccepts Q Z 1 1 := by
    unfold ProximalModelAccepts proximalGradientStep
    rw [prox_zero (by norm_num), (quadratic_gradient 1).gradient]
    norm_num [Real.inner_apply, Real.norm_eq_abs]
  have h2 : ¬ ProximalModelAccepts Q Z 1 2 := by
    unfold ProximalModelAccepts proximalGradientStep
    rw [prox_zero (by norm_num), (quadratic_gradient 1).gradient]
    norm_num [Real.inner_apply, Real.norm_eq_abs]
  have hd : Differentiable ℝ Q := fun z => (quadratic_gradient z).differentiableAt
  refine ⟨h1, h2, ⟨⟨proximalModelAccepts_of_le hd quadratic_lipschitz (by norm_num), ?_⟩,
    by norm_num, ?_⟩, ?_⟩
  · intro i hi
    change ProximalModelAccepts Q Z 1 (1 * 2 ^ i) at hi
    by_contra! h
    interval_cases i
    · exact h1 (by simpa using hi)
    · exact h2 (by simpa using hi)
  · rw [proximalGradientStep, prox_zero (by norm_num), (quadratic_gradient 1).gradient]
    norm_num
  · apply (proximalRejectionLimit_spec (by norm_num : (1 : ℝ) < 2) zero_lt_one 4).unique
    refine ⟨by norm_num, fun i hi => ?_⟩
    by_contra! h
    interval_cases i <;> norm_num at hi

theorem quadratic_orbit :
    ∃ M x j, ProximalBacktracking Q Z 2 M x x j ∧ M 0 = 1 ∧ x 0 = 1 ∧
      j 0 = 2 ∧ M 1 = 4 ∧ x 1 = 0 ∧
      (∀ N, ∑ k ∈ Finset.range N, (j k + 1) ≤ N + 2) ∧
      (∀ N > 0, Q (x N) ≤ 4 / (N : ℝ)) ∧ Tendsto x atTop (𝓝 0) := by
  have hd : Differentiable ℝ Q := fun z => (quadratic_gradient z).differentiableAt
  have hc : ConvexOn ℝ univ Q := by
    apply (convexOn_iff_gradient_monotone isOpen_univ convex_univ hd.differentiableOn).mpr
    intro a _ b _
    rw [(quadratic_gradient a).gradient, (quadratic_gradient b).gradient, Real.inner_apply]
    nlinarith [sq_nonneg (a - b)]
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingISTA (g := Z) hd quadratic_lipschitz
    (by norm_num : (1 : ℝ) < 2) zero_lt_one 1
  have hs := h.step 0
  rw [hM, hx] at hs
  obtain ⟨hj, hM₁, hx₁⟩ := hs.unique quadratic_two_rejections.2.2.1
  have hp : 0 ∈ minimizers (compositeValue Q Z) (effectiveDomain Z) := by
    refine ⟨EReal.zero_ne_top, isMinOn_iff.mpr fun y _ => ?_⟩
    simp [compositeValue]
    positivity
  have hg := isProperFunction_zero ℝ
  have hgc := convex_realEpigraph_zero ℝ
  refine ⟨M, x, j, h, hM, hx, hj, hM₁, hx₁, fun N => ?_, fun N hN => ?_, ?_⟩
  · simpa [hM, quadratic_two_rejections.2.2.2] using h.trials_le hd quadratic_lipschitz N
  · have hr := h.ista_gap_le hc hd quadratic_lipschitz hg hgc lowerSemicontinuous_const hp hN
    norm_num [compositeValue, hM, hx] at hr
    exact hr.trans_eq (by field_simp; norm_num)
  · obtain ⟨p, hp', ht⟩ := h.ista_tendsto hc hd quadratic_lipschitz hg hgc
      lowerSemicontinuous_const ⟨_, hp⟩
    have hle := isMinOn_iff.mp hp'.2 _ hp.1
    norm_num [compositeValue] at hle
    have he : p = 0 := by nlinarith
    rwa [he] at ht

theorem quadratic_fixed :
    ∃ M x j, ProximalBacktracking Q Z 2 M x x j ∧ x 0 = 1 ∧
      (∀ k, M k = 8 ∧ x (k + 1) = x k / 2) ∧ (∀ N, ∑ k ∈ Finset.range N, j k = 0) := by
  have hd : Differentiable ℝ Q := fun z => (quadratic_gradient z).differentiableAt
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingISTA (g := Z) hd quadratic_lipschitz
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 8) 1
  have hL : (↑(4 : ℝ≥0) : ℝ) ≤ M 0 := by norm_num [hM]
  refine ⟨M, x, j, h, hx, fun k => ⟨(h.fixed hd quadratic_lipschitz hL k).trans hM, ?_⟩,
    fun N => ?_⟩
  · rw [h.ista_fixed hd quadratic_lipschitz hL, hM, prox_zero (by norm_num),
      (quadratic_gradient _).gradient, smul_eq_mul]
    ring
  · apply Nat.eq_zero_of_le_zero
    exact (h.rejected_le hd quadratic_lipschitz N).trans
      ((proximalRejectionLimit_spec h.one_lt h.initial_pos 4).2 (by simpa using hL))

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "F" => (fun x : E => (x 0 ^ 2 + 4 * x 1 ^ 2) / 2)
local notation "G" => (fun _ : E => (0 : EReal))

private theorem axis_gradient (x : E) : HasGradientAt F !₂[x 0, 4 * x 1] x := by
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let B : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  have dh := ((A.hasFDerivAt (x := x)).pow 2).fun_add ((B.hasFDerivAt.pow 2).const_mul 4)
  rw [hasGradientAt_iff_hasFDerivAt]
  convert dh.mul_const (2 : ℝ)⁻¹ using 1
  · funext y
    rfl
  ext y
  simp [A, B, PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem first_axis :
    ConvexOn ℝ univ F ∧ LipschitzWith 4 (gradient F) ∧ ¬ LipschitzWith 1 (gradient F) ∧
      ProximalModelAccepts F G !₂[1, 0] 1 ∧ ¬ ProximalModelAccepts F G !₂[0, 1] 1 ∧
      ∀ u : E, F 0 - F u ≤ (‖(!₂[1, 0] : E) - u‖ ^ 2 - ‖(0 : E) - u‖ ^ 2) / 2 := by
  have hd : Differentiable ℝ F := fun z => (axis_gradient z).differentiableAt
  have hc : ConvexOn ℝ univ F := by
    apply (convexOn_iff_gradient_monotone isOpen_univ convex_univ hd.differentiableOn).mpr
    intro a _ b _
    rw [(axis_gradient a).gradient, (axis_gradient b).gradient]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
  have hl : LipschitzWith 4 (gradient F) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
    rw [(axis_gradient a).gradient, (axis_gradient b).gradient, NNReal.coe_ofNat,
      ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (a 0 - b 0)]
  have hz : proximalGradientStep F G (1 / 1) !₂[1, 0] = 0 := by
    rw [proximalGradientStep, prox_zero (by norm_num), (axis_gradient _).gradient]
    ext i
    fin_cases i <;> norm_num
  have ha : ProximalModelAccepts F G !₂[1, 0] 1 := by
    unfold ProximalModelAccepts
    rw [hz, (axis_gradient _).gradient]
    norm_num [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.inner_apply]
  have hr : ¬ ProximalModelAccepts F G !₂[0, 1] 1 := by
    unfold ProximalModelAccepts proximalGradientStep
    rw [prox_zero (by norm_num), (axis_gradient _).gradient]
    norm_num [PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.inner_apply]
  refine ⟨hc, hl, fun hl' => hr (proximalModelAccepts_of_le hd hl' (by norm_num)), ha, hr,
    fun u => ?_⟩
  have h := ha.step_le hc hd (isProperFunction_zero E) (convex_realEpigraph_zero E)
    lowerSemicontinuous_const zero_lt_one (u := u) EReal.zero_ne_top
  simpa only [hz, compositeValue, EReal.toReal_zero, add_zero, one_mul] using h

theorem projection_from_outside :
    let f := fun _ : ℝ => (0 : ℝ)
    let g := convexIndicator (Ici (0 : ℝ))
    ∃ M x j, ProximalBacktracking f g 2 M x x j ∧ x 0 = -1 ∧
      compositeObjective f g (x 0) = ⊤ ∧ x 1 = 0 ∧ x 1 ∈ effectiveDomain g ∧
      (∀ k, M k = 1) ∧ (∀ N, ∑ k ∈ Finset.range N, (j k + 1) ≤ N) := by
  intro f g
  have hd : Differentiable ℝ f := differentiable_const _
  have hgrad : gradient f = fun _ => 0 := funext fun z => (hasGradientAt_const z (0 : ℝ)).gradient
  have hl : LipschitzWith 0 (gradient f) := by rw [hgrad]; exact LipschitzWith.const _
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingISTA (g := g) hd hl
    (by norm_num : (1 : ℝ) < 2) zero_lt_one (-1)
  have hL : (↑(0 : ℝ≥0) : ℝ) ≤ M 0 := by norm_num [hM]
  have hx₁ : x 1 = 0 := by
    rw [show 1 = 0 + 1 from rfl, h.ista_fixed hd hl hL, hM, hx, hgrad]
    unfold g
    rw [prox_convexIndicator_eq_iff nonempty_Ici isClosed_Ici (convex_Ici _) (by norm_num),
      mem_minimizers_halfSquaredDist_iff (convex_Ici _)]
    refine ⟨by simp, fun y hy => ?_⟩
    simpa [Real.inner_apply] using hy
  refine ⟨M, x, j, h, hx, ?_, hx₁, by simp [hx₁, g], fun k => (h.fixed hd hl hL k).trans hM,
    fun N => ?_⟩
  · unfold g
    rw [hx, compositeObjective, convexIndicator_of_notMem (by norm_num), EReal.coe_add_top]
  · have hJ : proximalRejectionLimit 2 (M 0) 0 = 0 := Nat.eq_zero_of_le_zero
      ((proximalRejectionLimit_spec h.one_lt h.initial_pos 0).2 (by simpa using hL))
    simpa [hJ] using h.trials_le hd hl N

end Optimlib.Examples.ProximalBacktracking

#print axioms Optimlib.ProximalModelAccepts
#print axioms Optimlib.ProximalBacktrackingStep
#print axioms Optimlib.ProximalBacktracking
#print axioms Optimlib.proximalRejectionLimit
#print axioms Optimlib.proximalRejectionLimit_spec
#print axioms Optimlib.proximalModelAccepts_of_le
#print axioms Optimlib.existsUnique_proximalBacktrackingIndex
#print axioms Optimlib.exists_proximalBacktrackingStep
#print axioms Optimlib.ProximalBacktrackingStep.unique
#print axioms Optimlib.ProximalBacktrackingStep.pos
#print axioms Optimlib.ProximalModelAccepts.step_le
#print axioms Optimlib.ProximalBacktracking.pos
#print axioms Optimlib.ProximalBacktracking.mono
#print axioms Optimlib.ProximalBacktracking.mem
#print axioms Optimlib.ProximalBacktracking.step_le
#print axioms Optimlib.ProximalBacktracking.curvature_eq
#print axioms Optimlib.ProximalBacktracking.rejected_le
#print axioms Optimlib.ProximalBacktracking.trials_le
#print axioms Optimlib.ProximalBacktracking.fixed
#print axioms Optimlib.ProximalBacktracking.upper
#print axioms Optimlib.exists_backtrackingISTA
#print axioms Optimlib.ProximalBacktracking.ista_fixed
#print axioms Optimlib.ProximalBacktracking.ista_sum_bound
#print axioms Optimlib.ProximalBacktracking.ista_descent
#print axioms Optimlib.ProximalBacktracking.ista_antitone
#print axioms Optimlib.ProximalBacktracking.ista_fejer
#print axioms Optimlib.ProximalBacktracking.ista_gap_le_sum
#print axioms Optimlib.ProximalBacktracking.ista_gap_le
#print axioms Optimlib.ProximalBacktracking.ista_tendsto
#print axioms Optimlib.Examples.ProximalBacktracking.quadratic_two_rejections
#print axioms Optimlib.Examples.ProximalBacktracking.quadratic_orbit
#print axioms Optimlib.Examples.ProximalBacktracking.quadratic_fixed
#print axioms Optimlib.Examples.ProximalBacktracking.first_axis
#print axioms Optimlib.Examples.ProximalBacktracking.projection_from_outside
