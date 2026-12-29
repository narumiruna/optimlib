import Optimlib

set_option autoImplicit false

open Real Set Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.BregmanProjection

theorem euclidean {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)
    (x : H) :
    let p := metricProjection hne hcl hc x
    minimizers (fun y => ‖y - x‖ ^ 2 / 2) C = {p} ∧
    ∀ z ∈ C, ‖z - p‖ ^ 2 + ‖p - x‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
  intro p
  let f := fun y : H => (↑(‖y‖ ^ 2 / 2 : ℝ) : EReal)
  have hx : x ∈ interior (effectiveDomain f) := by simp [f]
  have hn : (C ∩ interior (effectiveDomain f)).Nonempty := by simpa [f] using hne
  have h := isLegendre_halfNormSq H
  have hg : gradient (fun z : H => ‖z‖ ^ 2 / 2) = id := funext gradient_halfNormSq
  have hp := (isBregmanStep_iff_metricProjection hne hcl hc x 0 p).mpr (by rw [sub_zero])
  have hm := (h.mem_bregmanMinimizers_iff (p := p) hx hc hn).mpr (by
    simpa only [effectiveDomain_coe, interior_univ, inter_univ, EReal.toReal_coe, hg,
      IsBregmanStep, zero_add] using hp)
  obtain ⟨q, _, he⟩ := h.exists_bregmanProjection hx hcl hc hn
  have hpq := mem_singleton_iff.mp (he ▸ hm : p ∈ ({q} : Set H))
  refine ⟨?_, fun z hz => ?_⟩
  · rw [← hpq] at he
    simpa only [EReal.toReal_coe, effectiveDomain_coe, inter_univ, hg, bregman_quadratic] using he
  · have hz' : z ∈ C ∩ effectiveDomain f := by simpa [f] using hz
    have ha := h.bregman_pythagorean hx hc hn hm hz'
    simp only [EReal.toReal_coe, hg, bregman_quadratic] at ha
    linarith

private noncomputable def entropy := fenchelConjugate (fun t : ℝ => (exp (t - 1) : EReal))

theorem entropy_legendre : IsLegendre entropy := by
  apply IsLegendre.fenchelConjugate
  have hs : StrictConvexOn ℝ univ (fun x : ℝ => exp (x - 1)) := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab => ?_⟩
    have he : a • x + b • y - 1 = a • (x - 1) + b • (y - 1) := by
      simp only [smul_eq_mul]
      linarith
    simpa only [he] using strictConvexOn_exp.2 (mem_univ (x - 1)) (mem_univ (y - 1))
      (fun heq => hxy (by linarith)) ha hb hab
  refine ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr hs.convexOn,
    (continuous_coe_real_ereal.comp (by fun_prop : Continuous (fun x : ℝ => exp (x - 1)))).lowerSemicontinuous,
    ⟨by simp, ?_, by simp⟩, ?_⟩
  · simp only [EReal.toReal_coe]
    fun_prop
  · intro s _ hc
    simpa only [EReal.toReal_coe] using hs.subset (subset_univ s) hc

theorem entropy_value (x : ℝ) :
    entropy x = if 0 ≤ x then (↑(x * log x) : EReal) else ⊤ := by
  unfold entropy
  rw [fenchelConjugate_translate (fun t : ℝ => (exp t : EReal)) 1 x, Real.inner_apply, mul_one]
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [fenchelConjugate_exp_of_neg h, EReal.top_add_coe, ite_eq_right h.not_ge]
  · simp [fenchelConjugate_exp_zero]
  · rw [fenchelConjugate_exp_of_pos h, ← EReal.coe_add, sub_add_cancel, ite_eq_left h.le]

private theorem entropy_domain : effectiveDomain entropy = Ici 0 := by
  ext x
  by_cases h : 0 ≤ x <;> simp [mem_effectiveDomain, entropy_value, h, -EReal.coe_mul]

local notation "F" => (fun x => EReal.toReal (entropy x))
local notation "D" => (bregman F (gradient F))

private theorem gradient_entropy {x : ℝ} (hx : 0 < x) : gradient F x = log x + 1 := by
  refine HasGradientAt.gradient ((hasDerivAt_mul_log hx.ne').hasGradientAt'.congr_of_eventuallyEq ?_)
  filter_upwards [lt_mem_nhds hx] with y hy
  simp [entropy_value, (show 0 < y from hy).le, -EReal.coe_mul]

theorem entropy_asymmetric :
    D (exp 2) 1 = D 1 (exp 2) + 4 ∧
    D (exp 2) 1 = bregman (fun y => (fenchelConjugate entropy y).toReal)
      (gradient (fun y => (fenchelConjugate entropy y).toReal)) (gradient F 1) (gradient F (exp 2)) := by
  refine ⟨?_, entropy_legendre.bregman_eq_conjugate (by simp [entropy_domain])
    (by simp [entropy_domain, exp_pos])⟩
  rw [bregman, bregman, gradient_entropy one_pos, gradient_entropy (exp_pos 2)]
  simp [entropy_value, (exp_pos 2).le, -EReal.coe_mul]
  ring

theorem missing_interior :
    ({0} ∩ interior (effectiveDomain entropy) : Set ℝ) = ∅ ∧
    minimizers (fun y => D y 1) ({0} ∩ effectiveDomain entropy) = {0} ∧
    convexSubdiff entropy 0 = ∅ ∧ ¬ DifferentiableAt ℝ F 0 := by
  refine ⟨by simp [entropy_domain], ?_, ?_, ?_⟩
  · ext z
    simp [minimizers, entropy_domain, isMinOn_iff]
    rintro rfl
    exact le_rfl
  · apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    have h := entropy_legendre.mem_interior_of_mem_convexSubdiff hu
    simp [entropy_domain] at h
  · intro h
    apply not_tendsto_nhds_of_tendsto_atBot tendsto_log_nhdsGT_zero (deriv F 0)
    apply (h.hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : 0 < x := hx
    simp [entropy_value, hx'.le, hx'.ne', -EReal.coe_mul]

end Optimlib.Examples.BregmanProjection

#print axioms Optimlib.bregman_nonneg_of_mem_convexSubdiff
#print axioms Optimlib.IsLegendre.bregman_eq_zero_iff
#print axioms Optimlib.IsLegendre.bregman_eq_conjugate
#print axioms Optimlib.IsLegendre.mem_bregmanMinimizers_iff
#print axioms Optimlib.IsLegendre.bregman_pythagorean
#print axioms Optimlib.IsLegendre.exists_bregmanProjection
#print axioms Optimlib.Examples.BregmanProjection.euclidean
#print axioms Optimlib.Examples.BregmanProjection.entropy_legendre
#print axioms Optimlib.Examples.BregmanProjection.entropy_value
#print axioms Optimlib.Examples.BregmanProjection.entropy_asymmetric
#print axioms Optimlib.Examples.BregmanProjection.missing_interior
