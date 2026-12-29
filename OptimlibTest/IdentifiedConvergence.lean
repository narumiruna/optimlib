import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology RealInnerProductSpace

namespace Optimlib.Examples.IdentifiedConvergence

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def design : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0

private theorem design_apply (w : Plane) : design w = w 0 := rfl

private theorem design_adjoint (y : ℝ) (j : Fin 2) :
    design.adjoint y j = if j = 0 then y else 0 := by
  have h := design.adjoint_inner_right (EuclideanSpace.single j 1) y
  simpa [design_apply, EuclideanSpace.inner_single_left, PiLp.single_apply, Real.inner_apply,
    eq_comm] using h

private noncomputable def solution : Plane := !₂[1, 0]

noncomputable def lassoOrbit (n : ℕ) : Plane :=
  !₂[1 + (1 / 2) ^ n, if n = 0 then 1 / 4 else 0]

theorem active_columns :
    ¬ Function.Injective design ∧
      LinearIndepOn ℝ (fun j => design (EuclideanSpace.single j 1)) {j | solution j ≠ 0} := by
  constructor
  · intro hi
    have h := hi (a₁ := !₂[0, 1]) (a₂ := 0) (by norm_num [design_apply])
    simpa using congrArg (fun w : Plane => w 1) h
  · rw [lasso_active_columns_iff]
    intro d hd hB
    ext i
    fin_cases i
    · exact hB
    · exact hd 1 (by simp [solution])

theorem active_minimizer : IsMinOn (lassoObjective design 2 1) univ solution := by
  rw [lasso_minimizer_iff design 2 zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
  intro j
  fin_cases j <;> norm_num [design_adjoint, design_apply, solution]

theorem lasso_step (n : ℕ) : lassoOrbit (n + 1) =
    proximalGradientStep (lassoSmooth design 2) (lassoPenalty 1) (1 / 2) (lassoOrbit n) := by
  symm
  rw [proximalGradientStep, (hasGradientAt_lassoSmooth design 2 (lassoOrbit n)).gradient,
    prox_eq_iff (isProperFunction_lassoPenalty (Fin 2) 1)
      (convex_realEpigraph_lassoPenalty (Fin 2) zero_le_one)
      (lowerSemicontinuous_lassoPenalty (Fin 2) 1) (by norm_num : (0 : ℝ) < 1 / 2),
    mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
  intro j
  fin_cases j
  · norm_num [lassoOrbit, design_adjoint, design_apply, pow_succ]
    ring_nf
    simp [abs_of_pos (by positivity : 0 < 1 + ((2 : ℝ) ^ n)⁻¹ * 2⁻¹)]
  · by_cases hn : n = 0 <;> norm_num [lassoOrbit, design_adjoint, hn]

theorem active_rank_rate :
    lassoOrbit 0 1 ≠ 0 ∧ (∀ k ≥ 1, lassoOrbit k 1 = 0 ∧ lassoOrbit k ≠ solution) ∧
      ∃ α > 0, ∃ N ≥ 1,
        IdentifiedRateFrom (lassoObjective design 2 1) lassoOrbit solution α (1 / 2) N := by
  have hnorm : ‖design‖ ≤ 1 :=
    design.opNorm_le_bound zero_le_one fun w => by rw [one_mul]; exact PiLp.norm_apply_le w 0
  have hLt : ‖design‖ ^ 2 * (1 / 2) ≤ 1 := by
    linarith only [pow_le_one₀ (n := 2) (norm_nonneg _) hnorm]
  refine ⟨by norm_num [lassoOrbit], ?_, lasso_identified_rate design 2 zero_lt_one
    (by norm_num) hLt active_minimizer ((lasso_active_columns_iff design solution).mp
      active_columns.2) lasso_step ?_⟩
  · intro k hk
    refine ⟨by simp [lassoOrbit, Nat.ne_of_gt hk], fun he => ?_⟩
    have h := congrArg (fun w : Plane => w 0) he
    norm_num [lassoOrbit, solution] at h
  · filter_upwards [eventually_ge_atTop 1] with k hk j
    fin_cases j <;> simp [solution, lassoOrbit, Nat.ne_of_gt hk]

theorem contraction_nonunit_step : identifiedFactor 1 (1 / 2) = 8 / 9 := by
  norm_num [identifiedFactor]

noncomputable def quartic (x : ℝ) : EReal := ↑(x ^ 4 : ℝ)

noncomputable def orbit (t : ℝ) (n : ℕ) : ℝ := (prox quartic t)^[n] 1

local notation "Z" => (fun _ : ℝ => (0 : ℝ))

private theorem quartic_convex : ConvexOn ℝ univ (fun x : ℝ => x ^ 4) :=
  Even.convexOn_pow (by decide)

private theorem quartic_subdiff (x : ℝ) : convexSubdiff quartic x = {4 * x ^ 3} := by
  apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton quartic_convex).mp
  simpa using (hasDerivAt_pow 4 x).hasGradientAt'

private theorem quartic_lsc : LowerSemicontinuous quartic :=
  (continuous_coe_real_ereal.comp (continuous_id.pow 4)).lowerSemicontinuous

theorem quartic_partly_smooth :
    IsPartlySmoothAt quartic univ 0 ∧
      -gradient Z 0 ∈ intrinsicInterior ℝ (convexSubdiff quartic 0) := by
  have hc : IsEmbeddedChartAt univ (0 : ℝ) id id := by
    refine ⟨rfl, contDiffAt_id, ?_, by simp, by rw [nhdsWithin_univ]; exact tendsto_id,
      by simp, by simp⟩
    simpa using (Function.injective_id (α := ℝ))
  constructor
  · refine IsPartlySmoothAt.of_chart hc (.of_forall fun _ =>
      ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩) ?_ ?_ ?_
    · simp only [quartic, id_eq, EReal.toReal_coe]
      fun_prop
    · intro v hv ε hε
      simp [quartic_subdiff] at hv
      subst v
      rw [nhdsWithin_univ]
      have ht : Tendsto (fun x : ℝ => 4 * x ^ 3) (𝓝 0) (𝓝 0) := by
        simpa using ((continuous_id.pow 3).const_mul (4 : ℝ)).tendsto 0
      filter_upwards [ht.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)] with x hx
      exact ⟨_, by rw [quartic_subdiff]; exact mem_singleton_self _, by rwa [← dist_eq_norm]⟩
    · simp [quartic_subdiff]
  · rw [quartic_subdiff, intrinsicInterior_singleton]
    simp [gradient]

variable {t : ℝ}

theorem quartic_step (t : ℝ) (n : ℕ) :
    orbit t (n + 1) = proximalGradientStep Z quartic t (orbit t n) := by
  rw [proximalGradientStep, show gradient Z (orbit t n) = 0 from gradient_const _ 0,
    smul_zero, sub_zero]
  exact Function.iterate_succ_apply' _ _ _

theorem quartic_identified (ht : 0 < t) :
    0 ∈ minimizers (compositeValue Z quartic) (effectiveDomain quartic) ∧
      Tendsto (orbit t) atTop (𝓝 0) ∧ ∀ᶠ n in atTop, orbit t n ∈ (univ : Set ℝ) := by
  have hp : 0 ∈ minimizers (compositeValue Z quartic) (effectiveDomain quartic) := by
    refine ⟨EReal.coe_ne_top _, fun y _ => ?_⟩
    simp only [compositeValue, quartic, EReal.toReal_coe, zero_add, zero_pow (by decide : 4 ≠ 0)]
    change 0 ≤ y ^ 4
    positivity
  have hlip : LipschitzWith 0 (gradient Z) := by
    rw [show gradient Z = fun _ => 0 from funext fun x => gradient_const x 0]
    exact LipschitzWith.const _
  obtain ⟨p, hp', hlim⟩ := proximalGradient_tendsto (convexOn_const _ convex_univ)
    (differentiable_const _) hlip (isProperFunction_coe _)
    (convex_realEpigraph_coe_iff.mpr quartic_convex) quartic_lsc ht (by simp)
    ⟨0, hp⟩ (quartic_step t)
  have hp0 : p = 0 := by
    have he := eq_of_mem_minimizers hp' hp
    simp only [compositeValue, EReal.toReal_coe] at he
    simpa using he
  exact ⟨hp, hp0 ▸ hlim, .of_forall fun _ => mem_univ _⟩

theorem quartic_recurrence (ht : 0 < t) (n : ℕ) :
    orbit t n = (1 + 4 * t * orbit t (n + 1) ^ 2) * orbit t (n + 1) := by
  have h := prox_mem_convexSubdiff (f := quartic) (isProperFunction_coe _)
    (convex_realEpigraph_coe_iff.mpr quartic_convex) quartic_lsc ht (orbit t n)
  have he : orbit t (n + 1) = prox quartic t (orbit t n) := Function.iterate_succ_apply' _ _ _
  rw [← he, quartic_subdiff, mem_singleton_iff, smul_eq_mul] at h
  field_simp at h
  linarith only [h]

theorem orbit_pos (ht : 0 < t) (n : ℕ) : 0 < orbit t n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    rw [quartic_recurrence ht n] at ih
    exact pos_of_mul_pos_right ih (by positivity)

theorem quartic_no_geometric_power (ht : 0 < t) (m N : ℕ) (C q : ℝ)
    (hq : q ∈ Ico (0 : ℝ) 1) :
    ¬ ∀ᶠ n in atTop, orbit t (N + n) ^ m ≤ C * q ^ n := by
  intro hbound
  obtain ⟨r, hqr, hr⟩ := exists_between hq.2
  have hr0 := hq.1.trans_lt hqr
  let v (n : ℕ) := orbit t (N + n) ^ m / r ^ n
  have hv (n : ℕ) : 0 < v n := div_pos (pow_pos (orbit_pos ht _) _) (pow_pos hr0 _)
  have hlim : Tendsto v atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq.1 hr0.le)
      ((div_lt_one hr0).mpr hqr)
    refine squeeze_zero' (.of_forall fun n => (hv n).le) ?_ (by simpa using h.const_mul C)
    filter_upwards [hbound] with n hn
    rw [div_pow, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hn (pow_nonneg hr0.le _)
  have htail : Tendsto (fun n => orbit t (N + n + 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Nat.add_comm N] using
      (quartic_identified ht).2.1.comp ((tendsto_add_atTop_nat 1).comp (tendsto_add_atTop_nat N))
  have hfactor : Tendsto (fun n => r * (1 + 4 * t * orbit t (N + n + 1) ^ 2) ^ m)
      atTop (𝓝 r) := by
    simpa using (((((htail.pow 2).const_mul (4 * t)).const_add 1).pow m).const_mul r)
  obtain ⟨k, hk⟩ := eventually_atTop.mp (hfactor.eventually_lt_const hr)
  have hmono (n : ℕ) (hn : k ≤ n) : v n ≤ v (n + 1) := by
    unfold v
    rw [← Nat.add_assoc, pow_succ, ← div_div, le_div_iff₀ hr0]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (pow_pos hr0 _),
      quartic_recurrence ht (N + n), mul_pow, mul_comm _ r, ← mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg (orbit_pos ht _).le _) (hk n hn).le
  refine (hv k).not_ge (ge_of_tendsto hlim (eventually_atTop.mpr ⟨k, ?_⟩))
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact ih.trans (hmono n hn)

theorem quartic_no_geometric_rate (ht : 0 < t) (N : ℕ) (C q : ℝ)
    (hq : q ∈ Ico (0 : ℝ) 1) :
    (¬ ∀ᶠ n in atTop, dist (orbit t (N + n)) 0 ≤ C * q ^ n) ∧
      ¬ ∀ᶠ n in atTop,
        compositeValue Z quartic (orbit t (N + n)) - compositeValue Z quartic 0 ≤ C * q ^ n := by
  constructor
  · simpa only [Real.dist_eq, sub_zero, abs_of_pos (orbit_pos ht _), pow_one] using
      quartic_no_geometric_power ht 1 N C q hq
  · simpa only [compositeValue, quartic, EReal.toReal_coe, zero_add, sub_zero,
      zero_pow (by decide : 4 ≠ 0)] using quartic_no_geometric_power ht 4 N C q hq

theorem quartic_not_identified_rate (ht : 0 < t) :
    ¬ ∃ α > 0, ∃ N ≥ 1,
      IdentifiedRateFrom (compositeValue Z quartic) (orbit t) 0 α t N := by
  rintro ⟨α, hα, N, _, hr⟩
  have hq := identifiedFactor_mem_Ioo hα ht
  exact (quartic_no_geometric_rate ht N _ _ ⟨hq.1.le, hq.2⟩).2
    (.of_forall fun n => (hr n).1.trans_eq (mul_comm _ _))

end Optimlib.Examples.IdentifiedConvergence

#print axioms Optimlib.identifiedFactor
#print axioms Optimlib.identifiedFactor_mem_Ioo
#print axioms Optimlib.IdentifiedRateFrom
#print axioms Optimlib.proximalGradient_identified_step_le
#print axioms Optimlib.proximalGradient_identified_rate_from
#print axioms Optimlib.proximalGradient_identified_rate
#print axioms Optimlib.proximalGradient_identified_rate_of_chart
#print axioms Optimlib.lassoSmooth
#print axioms Optimlib.convexOn_lassoSmooth
#print axioms Optimlib.compositeValue_lassoSmooth
#print axioms Optimlib.mem_minimizers_lassoSmooth_iff
#print axioms Optimlib.hasGradientAt_lassoSmooth
#print axioms Optimlib.differentiable_lassoSmooth
#print axioms Optimlib.lipschitzWith_gradient_lassoSmooth
#print axioms Optimlib.lasso_active_columns_iff
#print axioms Optimlib.lasso_restricted_growth
#print axioms Optimlib.lasso_identified_rate
#print axioms Optimlib.Examples.IdentifiedConvergence.design
#print axioms Optimlib.Examples.IdentifiedConvergence.design_apply
#print axioms Optimlib.Examples.IdentifiedConvergence.design_adjoint
#print axioms Optimlib.Examples.IdentifiedConvergence.solution
#print axioms Optimlib.Examples.IdentifiedConvergence.lassoOrbit
#print axioms Optimlib.Examples.IdentifiedConvergence.active_columns
#print axioms Optimlib.Examples.IdentifiedConvergence.active_minimizer
#print axioms Optimlib.Examples.IdentifiedConvergence.lasso_step
#print axioms Optimlib.Examples.IdentifiedConvergence.active_rank_rate
#print axioms Optimlib.Examples.IdentifiedConvergence.contraction_nonunit_step
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic
#print axioms Optimlib.Examples.IdentifiedConvergence.orbit
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_convex
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_subdiff
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_lsc
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_partly_smooth
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_step
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_identified
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_recurrence
#print axioms Optimlib.Examples.IdentifiedConvergence.orbit_pos
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_no_geometric_power
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_no_geometric_rate
#print axioms Optimlib.Examples.IdentifiedConvergence.quartic_not_identified_rate
