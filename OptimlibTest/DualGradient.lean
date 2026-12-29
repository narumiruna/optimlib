import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.Examples.DualGradient

private noncomputable def quadratic {H : Type*} [NormedAddCommGroup H] (x : H) : EReal :=
  ↑(‖x‖ ^ 2 / 2 : ℝ)

private theorem proper {H : Type*} [NormedAddCommGroup H] : IsProperFunction (quadratic (H := H)) :=
  isProperFunction_coe _

private theorem closed {H : Type*} [NormedAddCommGroup H] :
    LowerSemicontinuous (quadratic (H := H)) :=
  (continuous_coe_real_ereal.comp (show Continuous (fun x : H => ‖x‖ ^ 2 / 2) by
    fun_prop)).lowerSemicontinuous

private theorem strong {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    IsStronglyConvex (quadratic (H := H)) 1 := by
  unfold quadratic
  rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  refine (convexOn_const (0 : ℝ) convex_univ).congr ?_
  intro x _
  ring

private theorem quadratic_conjugate : fenchelConjugate (quadratic (H := ℝ)) = quadratic :=
  fenchelConjugate_halfNormSq

private theorem recovery {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    (A : H →L[ℝ] K) (y : K) : dualRecovery quadratic A y = -(A.adjoint y) := by
  unfold quadratic
  simpa only [halfSquaredDist, sub_zero, zero_sub] using
    dualRecovery_halfSquaredDist A 0 y

private noncomputable def constraint := convexIndicator ({0} : Set ℝ)

private theorem constraint_conjugate : fenchelConjugate constraint = fun _ => 0 := by
  rw [constraint, fenchelConjugate_convexIndicator]
  funext y
  simp [supportFunction]

theorem zero_map (y : ℝ) :
    let A : ℝ →L[ℝ] ℝ := 0
    dualRecovery quadratic A y = 0 ∧
      HasGradientAt (conjugateObjective quadratic (-A.adjoint)) 0 y ∧
      LipschitzWith 0 (gradient (conjugateObjective quadratic (-A.adjoint))) ∧
      dualGradientStep quadratic constraint A 3 y = y := by
  intro A
  refine ⟨by simp [recovery, A], ?_, ?_, ?_⟩
  · simpa [A] using strong.hasGradientAt_dualSmooth proper closed zero_lt_one A y
  · simpa [A] using strong.lipschitzWith_gradient_dualSmooth proper closed zero_lt_one A
  · rw [dualGradientStep_of_zero constraint_conjugate (by norm_num)]
    simp [A]

private abbrev V := EuclideanSpace ℝ (Fin 2)

theorem nonsymmetric_map :
    let e₀ : V := EuclideanSpace.single 0 1
    let e₁ : V := EuclideanSpace.single 1 1
    let A := InnerProductSpace.rankOne ℝ e₀ e₁
    A e₀ = 0 ∧ A.adjoint e₀ = e₁ ∧ dualRecovery quadratic A e₀ = -e₁ ∧
      HasGradientAt (conjugateObjective quadratic (-A.adjoint)) e₀ e₀ := by
  intro e₀ e₁ A
  have ha : A.adjoint e₀ = e₁ := by
    simp [A, e₀]
  have hb : A e₁ = e₀ := by
    simp [A, e₁]
  refine ⟨?_, ha, by rw [recovery, ha], ?_⟩
  · simp [A, e₀, e₁, EuclideanSpace.inner_single_left]
  · simpa only [recovery, ha, map_neg, hb, neg_neg] using
      strong.hasGradientAt_dualSmooth proper closed zero_lt_one A e₀

theorem rectangular_map (v : V) :
    let A := InnerProductSpace.rankOne ℝ v (1 : ℝ)
    let y := (2 : ℝ) • v
    dualRecovery quadratic A y = -(2 * ‖v‖ ^ 2) ∧
      HasGradientAt (conjugateObjective quadratic (-A.adjoint)) ((2 * ‖v‖ ^ 2) • v) y := by
  intro A y
  have hr : dualRecovery quadratic A y = -(2 * ‖v‖ ^ 2) := by
    rw [recovery, InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul, mul_one]
  refine ⟨hr, ?_⟩
  have h := strong.hasGradientAt_dualSmooth proper closed zero_lt_one A y
  rw [hr, map_neg, neg_neg] at h
  simpa [A] using h

private noncomputable abbrev I := ContinuousLinearMap.id ℝ ℝ

private noncomputable def y (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private theorem constraint_step (k : ℕ) :
    y (k + 1) = dualGradientStep quadratic constraint I (1 / 2) (y k) := by
  rw [dualGradientStep_of_zero constraint_conjugate (by norm_num), recovery]
  simp only [I, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, smul_eq_mul, y,
    pow_succ]
  ring

private theorem constraint_value (a : ℝ) :
    dualObjective quadratic constraint I a = a ^ 2 / 2 := by
  simp [dualObjective, compositeValue, conjugateObjective, I, constraint_conjugate,
    quadratic_conjugate, quadratic, Real.norm_eq_abs]

private theorem constraint_data : IsDualGradientData (quadratic (H := ℝ)) constraint 1 := by
  refine ⟨proper, closed, strong, one_pos, isProperFunction_convexIndicator_iff.mpr
    (singleton_nonempty _), convex_realEpigraph_convexIndicator (convex_singleton _), ?_⟩
  rw [constraint, lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
  exact isClosed_singleton.prod isClosed_Ici

private theorem constraint_saddle : fenchelGap quadratic constraint I.toLinearMap 0 0 = 0 := by
  rw [fenchelGap, fenchelDual, constraint_conjugate, quadratic_conjugate]
  simp [I, constraint, quadratic]

theorem constraint_dual_converges :
    y 0 = 1 ∧ (1 / 2 : ℝ) * (‖I‖ ^ 2 / 1) ≤ 1 ∧
      (∀ k, y (k + 1) = dualGradientStep quadratic constraint I (1 / 2) (y k)) ∧
      0 ∈ minimizers (dualObjective quadratic constraint I)
        (effectiveDomain (fenchelConjugate constraint)) ∧
      Tendsto (fun k => dualObjective quadratic constraint I (y k) -
        dualObjective quadratic constraint I 0) atTop (𝓝 0) := by
  refine ⟨by simp [y], by norm_num [I], constraint_step,
    constraint_data.dual_minimizer constraint_saddle, ?_⟩
  have hy : Tendsto y atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [constraint_value, zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero] using
    (hy.pow 2).div_const 2

theorem constraint_recovery_infeasible (k : ℕ) :
    let x := dualRecovery quadratic I (y k)
    x = -y k ∧ I x ∉ effectiveDomain constraint ∧
      fenchelGap quadratic constraint I.toLinearMap x (y k) = ⊤ := by
  intro x
  have hx : x = -y k := by simp [x, recovery, I]
  have hy : 0 < y k := by unfold y; positivity
  have hn : I x ∉ ({0} : Set ℝ) := by simp [I, hx, hy.ne']
  refine ⟨hx, by rwa [constraint, effectiveDomain_convexIndicator], ?_⟩
  have hg : constraint (I x) = ⊤ := convexIndicator_of_notMem hn
  change quadratic x + constraint (I x) - fenchelDual quadratic constraint I.toLinearMap (y k) = ⊤
  rw [hg, fenchelDual, constraint_conjugate, quadratic_conjugate, sub_zero, quadratic, quadratic,
    EReal.coe_add_top, ← EReal.coe_neg, EReal.top_sub_coe]

private noncomputable def penalty (a : ℝ) : EReal := ↑|a|

private theorem data : IsDualGradientData (quadratic (H := ℝ)) penalty 1 := by
  refine ⟨proper, closed, strong, one_pos, isProperFunction_coe _, ?_, ?_⟩
  · unfold penalty
    rw [convex_realEpigraph_coe_iff]
    exact (convexOn_norm convex_univ).congr fun x _ => Real.norm_eq_abs x
  · exact (continuous_coe_real_ereal.comp continuous_abs).lowerSemicontinuous

private theorem domain : effectiveDomain penalty = univ := effectiveDomain_coe _

private theorem lip : LipschitzWith 1 (fun a => (penalty a).toReal) := by
  simpa only [penalty, EReal.toReal_coe, ← Real.norm_eq_abs] using
    (lipschitzWith_one_norm (E := ℝ))

private theorem conjugate : fenchelConjugate penalty = convexIndicator (Icc (-1) 1) :=
  fenchelConjugate_abs

private theorem saddle : fenchelGap quadratic penalty I.toLinearMap 0 0 = 0 := by
  simp [fenchelGap, fenchelDual, conjugate, quadratic_conjugate, I, penalty, quadratic]

theorem from_qualification :
    ∃ z ∈ minimizers (dualObjective quadratic penalty I)
        (effectiveDomain (fenchelConjugate penalty)), dualRecovery quadratic I z = 0 := by
  have hp : IsMinOn (fun x => quadratic x + penalty (I x)) univ 0 := by
    rw [isMinOn_univ_iff]
    intro x
    simp only [quadratic, penalty, I, ContinuousLinearMap.id_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff, norm_zero, abs_zero, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero]
    positivity
  have hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain (quadratic (H := ℝ))),
      I a ∈ intrinsicInterior ℝ (effectiveDomain penalty) := by
    rw [domain, show effectiveDomain (quadratic (H := ℝ)) = univ from effectiveDomain_coe _]
    exact ⟨0, by simp, by simp⟩
  obtain ⟨z, hz⟩ := exists_fenchelGap_eq_zero_of_ri I data.proper data.proper_g
    (data.strong.convex_realEpigraph data.proper data.pos.le) data.convex_g hcq hp
  exact ⟨z, data.dual_minimizer hz, data.dualRecovery_eq hz⟩

private theorem ht : (0 : ℝ) < 1 / 4 := by norm_num

private theorem hLt : (1 / 4 : ℝ) * (‖I‖ ^ 2 / 1) ≤ 1 := by norm_num [I]

private theorem nonempty : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩

theorem projection (a : ℝ) :
    dualGradientStep quadratic penalty I (1 / 4) a =
      metricProjection nonempty isClosed_Icc (convex_Icc _ _) (a - 1 / 4 * a) := by
  rw [dualGradientStep_of_indicator conjugate nonempty isClosed_Icc (convex_Icc _ _) ht, recovery]
  simp [I, sub_eq_add_neg]

theorem infeasible_start :
    2 ∉ effectiveDomain (fenchelConjugate penalty) ∧
      dualGradientStep quadratic penalty I (1 / 4) 2 = 1 ∧
      dualGradientStep quadratic penalty I (1 / 4) 2 ∈ effectiveDomain (fenchelConjugate penalty) := by
  refine ⟨by norm_num [conjugate], ?_, dualGradientStep_mem data.proper_g data.convex_g
    data.closed_g ht _ _ _⟩
  rw [projection, metricProjection_eq_iff]
  refine ⟨by norm_num, fun a ha => ?_⟩
  rw [Real.inner_apply]
  nlinarith only [ha.2]

private noncomputable def plain (k : ℕ) : ℝ :=
  (dualGradientStep quadratic penalty I (1 / 4))^[k] (1 / 4)

private noncomputable def fast := acceleratedDualGradient quadratic penalty I (1 / 4) (1 / 4)

private theorem plain_step (i : ℕ) :
    plain (i + 1) = dualGradientStep quadratic penalty I (1 / 4) (plain i) :=
  Function.iterate_succ_apply' _ _ _

private theorem fast_step (i : ℕ) :
    fast (i + 1) = dualGradientStep quadratic penalty I (1 / 4) (acceleratedExtrapolate fast i) :=
  data.strong.acceleratedDualGradient_succ data.proper data.closed data.pos _ _ _ _ i

private theorem plain_one : plain 1 = 3 / 16 := by
  rw [plain_step 0, projection, show plain 0 = 1 / 4 from rfl,
    metricProjection_of_mem nonempty isClosed_Icc (convex_Icc _ _) (by norm_num)]
  norm_num

private theorem first_gap :
    fenchelGap quadratic penalty I.toLinearMap (dualRecovery quadratic I (plain 1)) (plain 1) =
      ↑(57 / 256 : ℝ) := by
  rw [data.fenchelGap_dualRecovery, fenchelYoungGap, conjugate, plain_one,
    convexIndicator_of_mem (by norm_num), add_zero, recovery, penalty, ← EReal.coe_sub]
  norm_num [I, Real.inner_apply]

theorem full_gap_exceeds_dual_bound :
    let δ := dualObjective quadratic penalty I (plain 1) - dualObjective quadratic penalty I 0
    let Δ := fenchelGap quadratic penalty I.toLinearMap (dualRecovery quadratic I (plain 1)) (plain 1)
    let B := ‖plain 0 - 0‖ ^ 2 / (2 * (1 / 4 : ℝ) * (1 : ℕ))
    fast 1 = plain 1 ∧ δ = 9 / 512 ∧ δ ≤ B ∧ B = 1 / 8 ∧ Δ = ↑(57 / 256 : ℝ) ∧
      (B : EReal) < Δ := by
  intro δ Δ B
  have hB : B = 1 / 8 := by norm_num [B, plain, Real.norm_eq_abs]
  refine ⟨?_, ?_, data.dualGradient_gap_le ht hLt (data.dual_minimizer saddle) plain_step
    (by decide : 0 < 1), hB, first_gap, ?_⟩
  · rw [fast_step 0, acceleratedExtrapolate_zero, plain_step 0]
    rfl
  · norm_num [δ, dualObjective, compositeValue, conjugateObjective, plain_one, I, conjugate,
      quadratic_conjugate, quadratic, Real.norm_eq_abs]
  · rw [show Δ = _ from first_gap, EReal.coe_lt_coe_iff, hB]
    norm_num

theorem measured_certificate :
    let x := dualRecovery quadratic I (plain 1)
    let D := fenchelDual quadratic penalty I.toLinearMap
    quadratic x + penalty (I x) - (quadratic (0 : ℝ) + penalty (I 0)) ≤ ↑(1 / 4 : ℝ) ∧
      D 0 - D (plain 1) ≤ ↑(1 / 4 : ℝ) ∧ ‖x - 0‖ ≤ √(2 * (1 / 4) / 1) := by
  refine data.certificate (x := dualRecovery quadratic I (plain 1)) (y := plain 1)
    (ε := 1 / 4) saddle ?_
  rw [first_gap, EReal.coe_le_coe_iff]
  norm_num

theorem positive_step_rates {k : ℕ} (hk : 0 < k) :
    let Q := dualObjective quadratic penalty I
    let box := effectiveDomain (fenchelConjugate penalty)
    let r := dualRecovery quadratic I
    plain k ∈ box ∧ fast k ∈ box ∧
      Q (plain k) - Q 0 ≤ ‖plain 0 - 0‖ ^ 2 / (2 * (1 / 4) * k) ∧
      Q (fast k) - Q 0 ≤ 2 * ‖fast 0 - 0‖ ^ 2 / ((1 / 4) * ((k : ℝ) + 1) ^ 2) ∧
      ‖r (plain k) - 0‖ ≤ ‖plain 0 - 0‖ / √(1 / 4 * 1 * k) ∧
      ‖r (fast k) - 0‖ ≤ 2 * ‖fast 0 - 0‖ / (√(1 / 4 * 1) * ((k : ℝ) + 1)) :=
  ⟨data.dualGradient_mem ht plain_step hk, data.dualGradient_mem ht fast_step hk,
    data.dualGradient_gap_le ht hLt (data.dual_minimizer saddle) plain_step hk,
    data.acceleratedDualGradient_gap_le ht hLt (data.dual_minimizer saddle) fast_step hk,
    data.dualGradient_recovery_le ht hLt saddle plain_step hk,
    data.acceleratedDualGradient_recovery_le ht hLt saddle fast_step hk⟩

private theorem plain_constant :
    dualGradientGapConstant I 1 1 (‖plain 0 - 0‖ ^ 2 / (2 * (1 / 4))) = 9 / 8 := by
  have hs : √(1 / 4 : ℝ) = 1 / 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
    norm_num
  norm_num [dualGradientGapConstant, I, plain, Real.norm_eq_abs, hs]

private theorem fast_constant :
    dualGradientGapConstant I 1 1 (2 * ‖fast 0 - 0‖ ^ 2 / (1 / 4)) = 5 / 2 := by
  norm_num [dualGradientGapConstant, I, fast, Real.norm_eq_abs]

theorem full_gap_rates {k : ℕ} (hk : 0 < k) :
    let Δ := fun a => fenchelGap quadratic penalty I.toLinearMap (dualRecovery quadratic I a) a
    Δ (plain k) ≤ ↑((9 / 8) / √k : ℝ) ∧ Δ (fast k) ≤ ↑((5 / 2) / ((k : ℝ) + 1) : ℝ) := by
  constructor
  · simpa only [plain_constant] using
      data.dualGradient_fenchelGap_le ht hLt saddle domain lip plain_step hk
  · simpa only [fast_constant] using
      data.acceleratedDualGradient_fenchelGap_le ht hLt saddle domain lip fast_step hk

theorem sufficient_steps :
    let Δ := fun a => fenchelGap quadratic penalty I.toLinearMap (dualRecovery quadratic I a) a
    Δ (plain 81) ≤ ↑(1 / 8 : ℝ) ∧ Δ (fast 19) ≤ ↑(1 / 8 : ℝ) := by
  refine ⟨data.dualGradient_fenchelGap_le_epsilon ht hLt saddle domain lip plain_step
    (by decide : 0 < 81) (by norm_num : (0 : ℝ) < 1 / 8) ?_,
    data.acceleratedDualGradient_fenchelGap_le_epsilon ht hLt saddle domain lip fast_step
      (by decide : 0 < 19) (by norm_num : (0 : ℝ) < 1 / 8) ?_⟩
  · rw [plain_constant]; norm_num
  · rw [fast_constant]; norm_num

end Optimlib.Examples.DualGradient

#print axioms Optimlib.IsStronglyConvex.quadratic_le_fenchelYoungGap
#print axioms Optimlib.inner_le_of_mem_domain_conjugate
#print axioms Optimlib.dualRecovery
#print axioms Optimlib.dualObjective
#print axioms Optimlib.IsStronglyConvex.domain_fenchelConjugate
#print axioms Optimlib.IsStronglyConvex.dualRecovery_subgradient
#print axioms Optimlib.IsStronglyConvex.isMinOn_iff_eq_dualRecovery
#print axioms Optimlib.IsStronglyConvex.hasGradientAt_dualSmooth
#print axioms Optimlib.IsStronglyConvex.lipschitzWith_gradient_dualSmooth
#print axioms Optimlib.dualRecovery_halfSquaredDist
#print axioms Optimlib.exists_fenchelGap_eq_zero_of_ri
#print axioms Optimlib.IsDualGradientData
#print axioms Optimlib.IsDualGradientData.coe_dualObjective
#print axioms Optimlib.IsDualGradientData.fenchelDual_eq_of_gap_eq_zero
#print axioms Optimlib.IsDualGradientData.dual_minimizer
#print axioms Optimlib.IsDualGradientData.dualObjective_sub_eq_gap
#print axioms Optimlib.IsDualGradientData.dualRecovery_sq_le
#print axioms Optimlib.IsDualGradientData.dualRecovery_le
#print axioms Optimlib.IsDualGradientData.dualRecovery_eq
#print axioms Optimlib.IsDualGradientData.certificate
#print axioms Optimlib.IsDualGradientData.fenchelGap_dualRecovery
#print axioms Optimlib.IsDualGradientData.fenchelGap_dualRecovery_le
#print axioms Optimlib.dualGradientStep
#print axioms Optimlib.dualGradientStep_of_zero
#print axioms Optimlib.dualGradientStep_of_indicator
#print axioms Optimlib.dualGradientStep_mem
#print axioms Optimlib.IsStronglyConvex.dualGradientStep_eq_prox
#print axioms Optimlib.acceleratedDualGradient
#print axioms Optimlib.acceleratedDualGradient_zero
#print axioms Optimlib.IsStronglyConvex.acceleratedDualGradient_succ
#print axioms Optimlib.dualGradientGapConstant
#print axioms Optimlib.IsDualGradientData.dualGradient_mem
#print axioms Optimlib.IsDualGradientData.dualGradient_gap_le
#print axioms Optimlib.IsDualGradientData.acceleratedDualGradient_gap_le
#print axioms Optimlib.IsDualGradientData.dualGradient_recovery_le
#print axioms Optimlib.IsDualGradientData.acceleratedDualGradient_recovery_le
#print axioms Optimlib.IsDualGradientData.dualGradient_fenchelGap_le
#print axioms Optimlib.IsDualGradientData.acceleratedDualGradient_fenchelGap_le
#print axioms Optimlib.IsDualGradientData.dualGradient_fenchelGap_le_epsilon
#print axioms Optimlib.IsDualGradientData.acceleratedDualGradient_fenchelGap_le_epsilon
#print axioms Optimlib.Examples.DualGradient.zero_map
#print axioms Optimlib.Examples.DualGradient.nonsymmetric_map
#print axioms Optimlib.Examples.DualGradient.rectangular_map
#print axioms Optimlib.Examples.DualGradient.constraint_dual_converges
#print axioms Optimlib.Examples.DualGradient.constraint_recovery_infeasible
#print axioms Optimlib.Examples.DualGradient.from_qualification
#print axioms Optimlib.Examples.DualGradient.projection
#print axioms Optimlib.Examples.DualGradient.infeasible_start
#print axioms Optimlib.Examples.DualGradient.full_gap_exceeds_dual_bound
#print axioms Optimlib.Examples.DualGradient.measured_certificate
#print axioms Optimlib.Examples.DualGradient.positive_step_rates
#print axioms Optimlib.Examples.DualGradient.full_gap_rates
#print axioms Optimlib.Examples.DualGradient.sufficient_steps
