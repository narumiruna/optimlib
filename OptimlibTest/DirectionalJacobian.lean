import Optimlib

/-!
# Directional selections, sharp remainders and a missing Lipschitz bound
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Optimlib.Examples.DirectionalJacobian

/-- The entire horizontal axis is a crease, but the horizontal slope there is one. -/
def crease (p : ℝ × ℝ) : ℝ := p.1 + |p.2|

theorem crease_lipschitz : LipschitzWith (1 + 1) crease := by
  have hs : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  exact LipschitzWith.prod_fst.add hs.norm

theorem crease_axis (a : ℝ) (d : ℝ × ℝ) : HasRightDerivative crease (a, 0) d (crease d) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [crease, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    abs_zero, add_zero, zero_add, abs_mul, abs_of_pos ht]
  rw [add_assoc, add_sub_cancel_left, ← mul_add, inv_mul_cancel_left₀ ht.ne']

/-- No linear map works for both vertical directions. -/
theorem crease_no_common_selection : ¬ ∃ V : (ℝ × ℝ) →L[ℝ] ℝ, ∀ d, V d = crease d := by
  rintro ⟨V, hV⟩
  have h := hV (-(0, 1))
  rw [map_neg, hV] at h
  norm_num [crease] at h

theorem crease_axis_nondifferentiable (a : ℝ) : ¬ DifferentiableAt ℝ crease (a, 0) := by
  intro h
  exact crease_no_common_selection ⟨_, fun d =>
    tendsto_nhds_unique (hasRightDerivative_fderiv h d) (crease_axis a d)⟩

/-- Selection works even on a line with no differentiability points. -/
theorem crease_horizontal_selection (a : ℝ) : ∃ V ∈ clarkeJacobian crease (a, 0), V (1, 0) = 1 := by
  simpa [crease] using (crease_axis a (1, 0)).exists_mem_clarkeJacobian
    (locallyLipschitzAt_of_lipschitzWith crease_lipschitz _)

theorem crease_rightDifferentiable (p : ℝ × ℝ) : RightDifferentiableAt crease p := by
  obtain ⟨a, b⟩ := p
  by_cases hb : b = 0
  · subst b
    exact fun d => ⟨_, crease_axis a d⟩
  have hd : DifferentiableAt ℝ crease (a, b) := by
    have hs := continuous_snd.tendsto (a, b)
    rcases lt_or_gt_of_ne hb with h | h
    · apply (differentiableAt_fst.fun_sub differentiableAt_snd).congr_of_eventuallyEq
      filter_upwards [hs.eventually_lt_const h] with z hz
      simp [crease, abs_of_neg hz, sub_eq_add_neg]
    · apply (differentiableAt_fst.fun_add differentiableAt_snd).congr_of_eventuallyEq
      filter_upwards [hs.eventually_const_lt h] with z hz
      simp [crease, abs_of_pos hz]
  exact fun d => ⟨_, hasRightDerivative_fderiv hd d⟩

theorem crease_radial (y : ℝ × ℝ) : HasRightDerivative crease y (y - 0) (crease y) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [sub_zero, show y + t • y = (1 + t) • y by rw [add_smul, one_smul]]
  have h : crease ((1 + t) • y) = (1 + t) * crease y := by
    simp [crease, smul_eq_mul, abs_mul, abs_of_pos (show 0 < 1 + t by positivity), mul_add]
  rw [h, one_add_mul, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']

/-- The directional remainder is exactly zero, even at nearby nonsmooth points. -/
theorem crease_remainders : SemismoothAt crease 0 ∧ StronglySemismoothAt crease 0 := by
  have hl := locallyLipschitzAt_of_lipschitzWith crease_lipschitz 0
  have hd : ∀ᶠ y in 𝓝 0, RightDifferentiableAt crease y := .of_forall crease_rightDifferentiable
  have hzero : crease 0 = 0 := by simp [crease]
  constructor
  · apply (semismoothAt_iff_exists_rightDerivative hl hd).mpr
    intro ε hε
    refine .of_forall fun y => ⟨_, crease_radial y, ?_⟩
    rw [hzero, sub_zero, sub_self, norm_zero]
    positivity
  · apply (semismoothOrderAt_iff_exists_rightDerivative zero_lt_one hl hd).mpr
    refine ⟨1, zero_lt_one, .of_forall fun y => ⟨_, crease_radial y, ?_⟩⟩
    rw [hzero, sub_zero, sub_self, norm_zero]
    positivity

/-- The quadratic error is sharp: an order-two test would require a cubic bound. -/
theorem square_order_sharp : StronglySemismoothAt (fun x : ℝ => x ^ 2) 0 ∧
    ¬ SemismoothOrderAt (fun x : ℝ => x ^ 2) 0 2 := by
  let q (x : ℝ) := x ^ 2
  have hd (y : ℝ) : HasStrictDerivAt q (2 * y) y := by
    simpa [q, pow_two, two_mul] using (hasStrictDerivAt_id y).fun_mul (hasStrictDerivAt_id y)
  have hl : LocallyLipschitzAt q 0 := (hd 0).hasStrictFDerivAt.exists_lipschitzOnWith
  have h0 : RightDifferentiableAt q 0 := fun d =>
    ⟨_, hasRightDerivative_fderiv (hd 0).hasDerivAt.differentiableAt d⟩
  have hr (y : ℝ) : HasRightDerivative q y (y - 0) (2 * y ^ 2) := by
    have h := hasRightDerivative_fderiv (hd y).hasDerivAt.differentiableAt (y - 0)
    rw [(hd y).hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, show (y - 0) * (2 * y) = 2 * y ^ 2 by ring] at h
    exact h
  have he (y v : ℝ) (hv : HasRightDerivative q y (y - 0) v) :
      ‖q y - q 0 - v‖ = ‖y - 0‖ ^ 2 := by
    rw [tendsto_nhds_unique hv (hr y), show q y - q 0 - 2 * y ^ 2 = -(y ^ 2) by unfold q; ring,
      norm_neg, norm_pow, sub_zero]
  constructor
  · apply (stronglySemismoothAt_iff_rightDerivative hl h0).mpr
    refine ⟨1, zero_lt_one, .of_forall fun y v hv => ?_⟩
    rw [he y v hv, one_mul]
  · intro h
    obtain ⟨C, _, hb⟩ := (semismoothOrderAt_iff_rightDerivative (by norm_num : (0 : ℝ) < 2)
      hl h0).mp h
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have hbad : 1 ≤ C * (0 : ℝ) := by
      apply ge_of_tendsto (ht.const_mul C)
      filter_upwards [ht.eventually hb, eventually_mem_nhdsWithin] with y hy (hy' : 0 < y)
      have hle := hy _ (hr y)
      rw [he _ _ (hr y), sub_zero, Real.norm_of_nonneg hy'.le, Real.rpow_add hy',
        Real.rpow_one, Real.rpow_two, ← mul_assoc] at hle
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hy')).mp
      rwa [one_mul]
    norm_num at hbad

/-- Without local Lipschitz continuity, a single exceptional line can determine the slope. -/
def needle (p : ℝ × ℝ) : ℝ := if p.2 = 0 then p.1 else 0

theorem needle_horizontal : HasRightDerivative needle 0 (1, 0) 1 := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  simp [needle, smul_eq_mul, ht.ne']

/-- Off the exceptional line the map is locally zero, so its limiting Jacobian is nonempty. -/
theorem needle_zero_mem : 0 ∈ clarkeJacobian needle 0 := by
  apply bJacobian_subset_clarkeJacobian
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t => ((0 : ℝ), t)) (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) :=
    tendsto_const_nhds.prodMk_nhds ht
  apply mem_closure_of_tendsto (hp.prodMk_nhds tendsto_const_nhds)
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  apply (hasFDerivAt_const (0 : ℝ) ((0 : ℝ), t)).congr_of_eventuallyEq
  filter_upwards [(continuous_snd.tendsto ((0 : ℝ), t)).eventually_ne ht.ne'] with z hz
  simp [needle, hz]

/-- At every differentiability point the two oblique secants agree for small positive steps. -/
theorem needle_action_zero {p : ℝ × ℝ} (hd : DifferentiableAt ℝ needle p) :
    fderiv ℝ needle p (1, 0) = 0 := by
  have hne : ∀ᶠ t : ℝ in 𝓝[>] 0, p.2 + t ≠ 0 := by
    by_cases h : p.2 = 0
    · filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
      simpa [h] using ht.ne'
    · have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      exact (ht.const_add p.2).eventually_ne (by simpa using h)
  have he : fderiv ℝ needle p (1, 1) = fderiv ℝ needle p (0, 1) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hasRightDerivative_fderiv hd (1, 1))
      (hasRightDerivative_fderiv hd (0, 1))
    filter_upwards [hne] with t ht
    simp [needle, smul_eq_mul, ht]
  rw [show ((1, 0) : ℝ × ℝ) = (1, 1) - (0, 1) by ext <;> norm_num, map_sub, he, sub_self]

theorem needle_no_selection : ¬ ∃ V ∈ clarkeJacobian needle 0, V (1, 0) = 1 := by
  let A := ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)
  have hsub : clarkeJacobian needle 0 ⊆ A ⁻¹' {0} :=
    clarkeJacobian_subset_of_eventually (isClosed_singleton.preimage A.continuous)
      ((convex_singleton (0 : ℝ)).linear_preimage A.toLinearMap)
      (.of_forall fun _ hd => needle_action_zero hd)
  rintro ⟨V, hV, hone⟩
  have hzero : V (1, 0) = 0 := hsub hV
  exact zero_ne_one (hzero.symm.trans hone)

theorem needle_not_locallyLipschitz : ¬ LocallyLipschitzAt needle 0 :=
  fun h => needle_no_selection (needle_horizontal.exists_mem_clarkeJacobian h)

end Optimlib.Examples.DirectionalJacobian

#print axioms Optimlib.linear_increment_le_of_fderiv_le
#print axioms Optimlib.HasRightDerivative.exists_mem_clarkeJacobian
#print axioms Optimlib.clarkeJacobian_remainder_iff_rightDerivative
#print axioms Optimlib.semismoothAt_iff_rightDerivative
#print axioms Optimlib.semismoothOrderAt_iff_rightDerivative
#print axioms Optimlib.stronglySemismoothAt_iff_rightDerivative
#print axioms Optimlib.semismoothAt_iff_exists_rightDerivative
#print axioms Optimlib.semismoothOrderAt_iff_exists_rightDerivative
#print axioms Optimlib.Examples.DirectionalJacobian.crease
#print axioms Optimlib.Examples.DirectionalJacobian.crease_lipschitz
#print axioms Optimlib.Examples.DirectionalJacobian.crease_axis
#print axioms Optimlib.Examples.DirectionalJacobian.crease_no_common_selection
#print axioms Optimlib.Examples.DirectionalJacobian.crease_axis_nondifferentiable
#print axioms Optimlib.Examples.DirectionalJacobian.crease_horizontal_selection
#print axioms Optimlib.Examples.DirectionalJacobian.crease_rightDifferentiable
#print axioms Optimlib.Examples.DirectionalJacobian.crease_radial
#print axioms Optimlib.Examples.DirectionalJacobian.crease_remainders
#print axioms Optimlib.Examples.DirectionalJacobian.square_order_sharp
#print axioms Optimlib.Examples.DirectionalJacobian.needle
#print axioms Optimlib.Examples.DirectionalJacobian.needle_horizontal
#print axioms Optimlib.Examples.DirectionalJacobian.needle_zero_mem
#print axioms Optimlib.Examples.DirectionalJacobian.needle_action_zero
#print axioms Optimlib.Examples.DirectionalJacobian.needle_no_selection
#print axioms Optimlib.Examples.DirectionalJacobian.needle_not_locallyLipschitz
