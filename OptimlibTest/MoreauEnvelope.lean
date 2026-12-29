/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Moreau envelope: reciprocal scales, polar signs and the Huber transition -/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.MoreauEnvelope

private theorem indicator_epigraph {H : Type*} (S : Set H) :
    realEpigraph (convexIndicator S) = S ×ˢ Ici (0 : ℝ) := by
  ext ⟨x, r⟩
  by_cases hx : x ∈ S <;> simp [mem_realEpigraph, hx]

/-- For `x²` the two proximal points are both nonzero. The dual step and input
must both be divided by two. -/
theorem quadratic_scaling :
    let f := fun x : ℝ => (↑(x ^ 2) : EReal)
    prox f 2 5 = 1 ∧ prox (fenchelConjugate f) (1 / 2) (5 / 2) = 2 ∧
      1 ∈ convexSubdiff (fenchelConjugate f) 2 := by
  intro f
  have hf : IsProperFunction f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph f) := by
    have h : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
    simpa only [realEpigraph, f, mem_univ, true_and, EReal.coe_le_coe_iff] using h.convex_epigraph
  have hsq : Continuous (fun x : ℝ => x ^ 2) := continuous_id.pow 2
  have hl : LowerSemicontinuous f := (continuous_coe_real_ereal.comp hsq).lowerSemicontinuous
  have hs : 2 ∈ convexSubdiff f 1 := by
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun y => ?_⟩
    unfold f
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, Real.inner_apply]
    nlinarith only [sq_nonneg (y - 1)]
  have hp : prox f 2 5 = 1 := by
    rw [prox_eq_iff hf hc hl (by norm_num : (0 : ℝ) < 2)]
    norm_num [smul_eq_mul]
    exact hs
  refine ⟨hp, ?_, (mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl 1 2).mp hs⟩
  have hd := prox_add_smul_prox_fenchelConjugate hf hc hl (by norm_num : (0 : ℝ) < 2) 5
  norm_num [hp, smul_eq_mul] at hd ⊢
  linarith only [hd]

/-- On a cone, the scaled dual proximal term is the polar projection. In the
positive-dual convention it is the negative of the projection of `-x`. -/
theorem cone_polar_sign {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (K : ProperCone ℝ H) {t : ℝ} (ht : 0 < t) (x : H) :
    t • prox (fenchelConjugate (convexIndicator (K : Set H))) t⁻¹ (t⁻¹ • x) =
        coneProjection (conePolar (K : Set H)) x ∧
      coneProjection (conePolar (K : Set H)) x =
        -coneProjection (ProperCone.innerDual (K : Set H)) (-x) := by
  have hp (C : ProperCone ℝ H) {a : ℝ} (ha : 0 < a) :
      prox (convexIndicator (C : Set H)) a x = coneProjection C x := by
    rw [prox_convexIndicator_eq_iff C.nonempty C.isClosed C.convex ha,
      mem_minimizers_iff_coneProjection]
  have hf := isProperFunction_convexIndicator_iff.mpr K.nonempty
  have hc : Convex ℝ (realEpigraph (convexIndicator (K : Set H))) := by
    rw [indicator_epigraph]
    exact K.convex.prod (convex_Ici _)
  have hl : LowerSemicontinuous (convexIndicator (K : Set H)) := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, indicator_epigraph]
    exact K.isClosed.prod isClosed_Ici
  have h := prox_add_smul_prox_fenchelConjugate hf hc hl ht x
  have h₁ := prox_add_smul_prox_fenchelConjugate hf hc hl zero_lt_one x
  rw [hp K ht] at h
  rw [inv_one, one_smul, one_smul, fenchelConjugate_convexIndicator_cone, hp K zero_lt_one,
    hp (conePolar (K : Set H)) zero_lt_one] at h₁
  refine ⟨add_left_cancel (h.trans h₁.symm), ?_⟩
  apply add_left_cancel (a := coneProjection K x)
  rw [h₁, ← sub_eq_add_neg]
  exact (moreau_decomposition K x).1

/-- The open positive ray loses the inverse-subgradient implication at the missing endpoint. -/
theorem open_ray_not_closed :
    let f := convexIndicator (Ioi (0 : ℝ))
    IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧ ¬ LowerSemicontinuous f ∧
      0 ∉ convexSubdiff f 0 ∧ 0 ∈ convexSubdiff (fenchelConjugate f) 0 := by
  intro f
  have hf : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr nonempty_Ioi
  have hc : Convex ℝ (realEpigraph f) := by
    unfold f
    rw [indicator_epigraph]
    exact (convex_Ioi _).prod (convex_Ici _)
  have hn : 0 ∉ convexSubdiff f 0 := by simp [mem_convexSubdiff, f]
  have hz : fenchelConjugate f 0 ≤ 0 := by
    rw [← EReal.coe_zero, fenchelConjugate_le_coe_iff]
    intro y
    by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [f, hy]
  have hd : 0 ∈ convexSubdiff (fenchelConjugate f) 0 := by
    refine ⟨ne_top_of_le_ne_top EReal.zero_ne_top hz, hf.fenchelConjugate_ne_bot 0, fun v => ?_⟩
    rw [inner_zero_left, EReal.coe_zero, add_zero]
    refine hz.trans ?_
    by_contra! hv
    obtain ⟨r, hr, hr₀⟩ := EReal.exists_between_coe_real hv
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr₀
    obtain ⟨y, hy, hyv⟩ := exists_pos_mul_lt (neg_pos.mpr hr₀) (-v)
    have h := (inner_sub_le_fenchelConjugate f y v).trans_lt hr
    rw [show f y = 0 from convexIndicator_of_mem (mem_Ioi.mpr hy), sub_zero,
      EReal.coe_lt_coe_iff, Real.inner_apply] at h
    linarith only [h, hyv]
  refine ⟨hf, hc, fun hl => hn ?_, hn, hd⟩
  exact (mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl 0 0).mpr hd

/-- The absolute value as an extended-real cost. -/
noncomputable def absCost (x : ℝ) : EReal := ↑|x|

private theorem absCost_proper : IsProperFunction absCost :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private theorem absCost_convex : Convex ℝ (realEpigraph absCost) := by
  simpa only [realEpigraph, absCost, mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
    using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph

private theorem absCost_lsc : LowerSemicontinuous absCost :=
  (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous

/-- Soft thresholding gives the quadratic central branch and both linear tails. -/
theorem abs_envelope {t : ℝ} (ht : 0 < t) (x : ℝ) :
    moreauEnvelope absCost t x = if |x| ≤ t then x ^ 2 / (2 * t) else |x| - t / 2 := by
  rw [moreauEnvelope_eq absCost_proper absCost_convex absCost_lsc ht,
    show prox absCost t x = softThreshold t x from prox_abs ht x, absCost, EReal.toReal_coe,
    halfSquaredDist, Real.norm_eq_abs, sq_abs, softThreshold]
  by_cases hx : |x| ≤ t
  · rw [ite_eq_left hx, ite_eq_right (not_lt.mpr (abs_le.mp hx).1),
      ite_eq_right (not_lt.mpr (abs_le.mp hx).2), abs_zero]
    ring
  rw [ite_eq_right hx]
  rcases lt_abs.mp (lt_of_not_ge hx) with h | h
  · rw [ite_eq_right (by linarith : ¬ x < -t), ite_eq_left h, abs_of_pos (sub_pos.mpr h),
      abs_of_pos (ht.trans h)]
    field_simp
    ring
  · rw [ite_eq_left (by linarith : x < -t), abs_of_neg (by linarith : x + t < 0),
      abs_of_neg (by linarith : x < 0)]
    field_simp
    ring

/-- The gradient is clipped to the interval `[-1,1]`. -/
theorem abs_gradient {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasGradientAt (moreauEnvelope absCost t)
      (if x < -t then -1 else if t < x then 1 else x / t) x := by
  have h := hasGradientAt_moreauEnvelope absCost_proper absCost_convex absCost_lsc ht x
  rw [show prox absCost t x = softThreshold t x from prox_abs ht x, softThreshold, smul_eq_mul] at h
  convert h using 1
  split_ifs <;> field_simp <;> ring

/-- At both transition points the interior slope equals the adjacent exterior slope.
The two points also attain the Lipschitz bound. -/
theorem abs_gradient_thresholds {t : ℝ} (ht : 0 < t) :
    let e := moreauEnvelope absCost t
    HasGradientAt e (-1) (-t) ∧ HasGradientAt e 1 t ∧
      ‖gradient e t - gradient e (-t)‖ = t⁻¹ * ‖t - (-t)‖ := by
  intro e
  have hl : HasGradientAt e (-1) (-t) := by
    simpa [show ¬ t < -t by linarith, neg_div, ht.ne'] using abs_gradient ht (-t)
  have hr : HasGradientAt e 1 t := by
    simpa [show ¬ t < -t by linarith, ht.ne'] using abs_gradient ht t
  refine ⟨hl, hr, ?_⟩
  rw [hl.gradient, hr.gradient, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - -1),
    Real.norm_of_nonneg (by linarith : 0 ≤ t - -t)]
  field_simp

/-- Smoothing the cusp gives a convex differentiable objective with the same unique minimizer. -/
theorem abs_smoothing {t : ℝ} (ht : 0 < t) :
    let e := moreauEnvelope absCost t
    ConvexOn ℝ univ e ∧ LipschitzWith (t⁻¹).toNNReal (gradient e) ∧
      ∀ x, IsMinOn e univ x ↔ x = 0 := by
  intro e
  refine ⟨convexOn_moreauEnvelope absCost_proper absCost_convex absCost_lsc ht,
    lipschitzWith_gradient_moreauEnvelope absCost_proper absCost_convex absCost_lsc ht, fun x => ?_⟩
  unfold e
  rw [isMinOn_moreauEnvelope_iff absCost_proper absCost_convex absCost_lsc ht, isMinOn_univ_iff]
  simp only [absCost, EReal.coe_le_coe_iff]
  exact ⟨fun h => abs_nonpos_iff.mp (by simpa only [abs_zero] using h 0),
    by rintro rfl y; simpa only [abs_zero] using abs_nonneg y⟩

/-- The distance formula on a translated half-line, outside and inside its effective domain. -/
theorem half_line_distance :
    let e := moreauEnvelope (convexIndicator (Ici (1 : ℝ))) 2
    e (-3) = 4 ∧ e 3 = 0 := by
  have hd : Metric.infDist (-3 : ℝ) (Ici 1) = 4 := by
    apply le_antisymm
    · exact (Metric.infDist_le_dist_of_mem self_mem_Ici).trans (by norm_num [Real.dist_eq])
    refine (Metric.le_infDist nonempty_Ici).mpr fun y hy => ?_
    rw [Real.dist_eq]
    exact le_trans (by linarith [mem_Ici.mp hy]) (neg_le_abs _)
  have he := moreauEnvelope_convexIndicator (nonempty_Ici (a := (1 : ℝ))) isClosed_Ici
    (convex_Ici _) (by norm_num : (0 : ℝ) < 2)
  norm_num [he, hd, Metric.infDist_zero_of_mem (show (3 : ℝ) ∈ Ici 1 by norm_num)]

/-- At step zero the penalty vanishes, so every base point minimizes the formal envelope. -/
theorem zero_step_changes_minimizers :
    (∀ x, moreauEnvelopeValue absCost 0 x = 0) ∧
      IsMinOn (moreauEnvelope absCost 0) univ 1 ∧ ¬ IsMinOn absCost univ 1 := by
  have hz (x : ℝ) : moreauEnvelopeValue absCost 0 x = 0 := by
    unfold moreauEnvelopeValue
    refine le_antisymm ((iInf_le _ 0).trans ?_) (le_iInf fun y => ?_) <;>
      simp [proxObjective, absCost]
  refine ⟨hz, by simp [isMinOn_univ_iff, moreauEnvelope, hz], fun hm => ?_⟩
  have h := isMinOn_univ_iff.mp hm 0
  rw [absCost, absCost, EReal.coe_le_coe_iff] at h
  norm_num at h

/-- An empty effective domain gives no real envelope value and an improper conjugate. -/
theorem empty_domain (x : ℝ) :
    let f := convexIndicator (∅ : Set ℝ)
    moreauEnvelopeValue f 1 x = ⊤ ∧ (¬ ∃ r : ℝ, moreauEnvelopeValue f 1 x = r) ∧
      fenchelConjugate f x = ⊥ := by
  simp [moreauEnvelopeValue, proxObjective, fenchelConjugate_convexIndicator, supportFunction]

end Optimlib.Examples.MoreauEnvelope

#print axioms Optimlib.realEpigraph_fenchelConjugate
#print axioms Optimlib.convex_realEpigraph_fenchelConjugate
#print axioms Optimlib.lowerSemicontinuous_fenchelConjugate
#print axioms Optimlib.IsProperFunction.fenchelConjugate
#print axioms Optimlib.mem_convexSubdiff_iff_mem_convexSubdiff_conjugate
#print axioms Optimlib.moreauEnvelopeValue
#print axioms Optimlib.fenchelConjugate_convexIndicator_cone
#print axioms Optimlib.prox_add_smul_prox_fenchelConjugate
#print axioms Optimlib.moreauEnvelopeValue_eq_proxObjective
#print axioms Optimlib.moreauEnvelopeValue_finite
#print axioms Optimlib.moreauEnvelope
#print axioms Optimlib.moreauEnvelope_convexIndicator
#print axioms Optimlib.coe_moreauEnvelope
#print axioms Optimlib.moreauEnvelope_eq
#print axioms Optimlib.moreauEnvelope_bounds
#print axioms Optimlib.convexOn_moreauEnvelope
#print axioms Optimlib.hasGradientAt_moreauEnvelope
#print axioms Optimlib.lipschitzWith_gradient_moreauEnvelope
#print axioms Optimlib.isMinOn_moreauEnvelope_iff
#print axioms Optimlib.Examples.MoreauEnvelope.indicator_epigraph
#print axioms Optimlib.Examples.MoreauEnvelope.quadratic_scaling
#print axioms Optimlib.Examples.MoreauEnvelope.cone_polar_sign
#print axioms Optimlib.Examples.MoreauEnvelope.open_ray_not_closed
#print axioms Optimlib.Examples.MoreauEnvelope.absCost
#print axioms Optimlib.Examples.MoreauEnvelope.absCost_proper
#print axioms Optimlib.Examples.MoreauEnvelope.absCost_convex
#print axioms Optimlib.Examples.MoreauEnvelope.absCost_lsc
#print axioms Optimlib.Examples.MoreauEnvelope.abs_envelope
#print axioms Optimlib.Examples.MoreauEnvelope.abs_gradient
#print axioms Optimlib.Examples.MoreauEnvelope.abs_gradient_thresholds
#print axioms Optimlib.Examples.MoreauEnvelope.abs_smoothing
#print axioms Optimlib.Examples.MoreauEnvelope.half_line_distance
#print axioms Optimlib.Examples.MoreauEnvelope.zero_step_changes_minimizers
#print axioms Optimlib.Examples.MoreauEnvelope.empty_domain
