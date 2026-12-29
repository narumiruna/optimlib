import Optimlib

set_option autoImplicit false

open Filter Metric Set Optimlib.AdaptiveRestart
open scoped Topology

namespace Optimlib.Examples.PolyhedralConvergence

theorem sharp_composition :
    let A := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let h := fun x : ℝ => x ^ 2
    LipschitzWith 18 (gradient (h ∘ A)) ∧ ¬LipschitzWith 17 (gradient (h ∘ A)) := by
  intro A h
  have hg (x : ℝ) : HasGradientAt h (2 * x) x := by
    apply HasDerivAt.hasGradientAt'
    simpa using (hasDerivAt_id' x).fun_pow 2
  have hd : Differentiable ℝ h := fun x => (hg x).differentiableAt
  have hl : LipschitzWith 2 (gradient h) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [(hg x).gradient, (hg y).gradient, ← mul_sub, norm_mul]
    norm_num
  constructor
  · convert lipschitzWith_gradient_comp_clm A hd hl using 1
    apply NNReal.eq
    norm_num [A, norm_smul]
  · intro hbad
    have hb := lipschitzWith_iff_norm_sub_le.mp hbad 1 0
    rw [gradient_comp_clm A hd, gradient_comp_clm A hd, (hg _).gradient, (hg _).gradient] at hb
    norm_num [A, ContinuousLinearMap.adjoint_id] at hb

local notation "B" => (0 : ℝ →L[ℝ] ℝ)
local notation "H" => halfSquaredDist (0 : ℝ)
local notation "F" => (H ∘ B)
local notation "G" => (fun x : ℝ => ((|x| : ℝ) : EReal))
local notation "T" => (1 / 4 : ℝ)

private theorem strong : StrongConvexOn univ 1 H := by
  rw [strongConvexOn_iff_convex]
  refine (convexOn_const 0 convex_univ).congr fun x _ => ?_
  rw [halfSquaredDist, sub_zero]
  ring

private theorem diff : Differentiable ℝ H :=
  fun x => (hasGradientAt_halfSquaredDist 0 x).differentiableAt

private theorem lip : LipschitzWith 1 (gradient H) := by
  have he : gradient H = id := funext fun x => by
    rw [(hasGradientAt_halfSquaredDist 0 x).gradient, sub_zero]
    rfl
  rw [he]
  exact LipschitzWith.id

private theorem convex_f : ConvexOn ℝ univ F :=
  (strongConvexOn_zero.mp (strong.mono zero_le_one)).comp_linearMap (B).toLinearMap

private theorem lip_f : LipschitzWith 0 (gradient F) := by
  simpa only [norm_zero, nnNorm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    one_mul] using lipschitzWith_gradient_comp_clm B diff lip

private theorem grad (x : ℝ) : gradient F x = 0 := by
  rw [gradient_comp_clm B diff]
  simp

private theorem value (x : ℝ) : compositeValue F G x = |x| := by simp [compositeValue, halfSquaredDist]

private theorem boundary : 1 ∈ compositeSublevel F G 1 := ⟨EReal.coe_ne_top _, by rw [value, abs_one]⟩

private theorem growth : HasCompositeQuadraticGrowth F G 0 2 1 := by
  have hp : 0 ∈ minimizers (compositeValue F G) (effectiveDomain G) := by
    refine ⟨EReal.coe_ne_top _, isMinOn_iff.mpr fun x _ => ?_⟩
    rw [value, value, abs_zero]
    exact abs_nonneg _
  refine ⟨hp, fun x hx => ?_⟩
  have h : |x| ≤ 1 := (value x).symm.le.trans hx.2
  have hs := pow_le_pow_left₀ (infDist_nonneg (x := x)) (infDist_le_dist_of_mem hp) 2
  rw [dist_zero_right, Real.norm_eq_abs] at hs
  rw [value, value, abs_zero]
  nlinarith only [hs, mul_le_mul_of_nonneg_left h (abs_nonneg x)]

theorem level_bounds : ∃ α > 0, HasProximalPLOn F G T 0 (min 1 (α * T / 2) / (2 * T))
    (compositeSublevel F G 1) ∧ HasLuoTsengErrorBound F G T (T + 2 / α) 1 1 := by
  obtain ⟨α, hα, _, hpl, hb⟩ := polyhedral_error_bounds B one_pos strong diff lip
    (isProperFunction_coe _) isPolyhedralFunction_abs growth.1 (by norm_num : 0 < T)
    (by simp) ((growth.1.2 boundary.1).trans boundary.2)
  rw [value, abs_zero] at hpl
  exact ⟨α, hα, hpl, hb 1⟩

local notation "U" => (fun n : ℕ => (proximalGradientStep F G T)^[n] 1)

private theorem orbit (i : ℕ) : U (i + 1) = proximalGradientStep F G T (U i) :=
  Function.iterate_succ_apply' _ _ _

theorem abs_rates (k : ℕ) : |U k| ≤ (7 / 8) ^ k ∧
    infDist (U k) (minimizers (compositeValue F G) (effectiveDomain G)) ≤ Real.sqrt (7 / 8) ^ k := by
  have h := growth.proximalGradient_rate convex_f (diff.comp (B).differentiable) lip_f
    (isProperFunction_coe _) isPolyhedralFunction_abs.convex isPolyhedralFunction_abs.lowerSemicontinuous
    (by norm_num : 0 < T) (by simp) two_pos (u := U) boundary orbit k
  rw [value, value, value, Function.iterate_zero_apply] at h
  norm_num at h ⊢
  exact h

theorem orbit_tendsto : Tendsto U atTop (𝓝 0) := by
  obtain ⟨y, hy, hlim, _⟩ := growth.proximalGradient_dist_le convex_f (diff.comp (B).differentiable)
    lip_f (isProperFunction_coe _) isPolyhedralFunction_abs.convex
    isPolyhedralFunction_abs.lowerSemicontinuous (by norm_num : 0 < T) (by simp) two_pos
    (u := U) boundary orbit
  have he := eq_of_mem_minimizers hy growth.1
  rw [value, value, abs_zero, abs_eq_zero] at he
  rwa [he] at hlim

theorem fixed_half (k : ℕ) : |restartedFISTA F G T 3 1 k| ≤ (1 / 2) ^ k := by
  have h := growth.restartedFISTA_half convex_f (diff.comp (B).differentiable) lip_f
    (isProperFunction_coe _) isPolyhedralFunction_abs.convex isPolyhedralFunction_abs.lowerSemicontinuous
    (by norm_num : 0 < T) (by simp) two_pos (by decide : 0 < 3) (by norm_num) boundary k
  simpa only [value, abs_zero, abs_one, sub_zero, mul_one] using h

theorem common_restart_level : ∃ α > 0, ∀ m : ℕ, 0 < m →
    (8 ≤ α * T * ((m : ℝ) + 1) ^ 2 → ∀ k : ℕ, |restartedFISTA F G T m 1 k| ≤ (1 / 2) ^ k) ∧
    HasStartBound F G T 1 m (T + 2 / α) := by
  obtain ⟨α, hα, _, h⟩ := polyhedral_restart_bounds B one_pos strong diff lip (isProperFunction_coe _)
    isPolyhedralFunction_abs growth.1 (by norm_num : 0 < T) (by simp) boundary
  refine ⟨α, hα, fun m hm => ⟨fun hlen k => ?_, (h m hm).2.1⟩⟩
  simpa only [value, abs_zero, abs_one, sub_zero, mul_one] using (h m hm).1 hlen k

local notation "S" => (initial F G T 1 1)
local notation "A" => (run F G T 1 1)

private theorem mapping (x : ℝ) : gradientMapping F G T x = T⁻¹ * (x - softThreshold T x) := by
  rw [gradientMapping, proximalGradientStep, grad, smul_zero, sub_zero, prox_abs (by norm_num),
    smul_eq_mul]

theorem adaptive_cost (N : ℕ) : ∃ n ≤ N + 5,
    (A n).residual ≤ 1 / 2 ^ N ∧ (A n).rejected ≤ 5 ∧
    (A n).iterations + 1 ≤ (N + 1) * 32 ∧ (A n).evaluations ≤ 1 + N + 5 := by
  have hb := growth.adaptiveRestart_startBound convex_f (diff.comp (B).differentiable) lip_f
    (isProperFunction_coe _) isPolyhedralFunction_abs.convex isPolyhedralFunction_abs.lowerSemicontinuous
    (by norm_num : 0 < T) (by simp) two_pos one_pos boundary
  obtain ⟨n, hn, _, hr, hj, hi, he, _⟩ := complexity convex_f (diff.comp (B).differentiable) lip_f
    (isProperFunction_coe _) isPolyhedralFunction_abs.convex isPolyhedralFunction_abs.lowerSemicontinuous
    (by norm_num : 0 < T) (by simp) hb one_pos boundary.1 N
  rw [mapping] at hr
  norm_num [rejectionLimit, show Nat.clog 2 19 = 5 by decide, softThreshold] at hn hr hj hi he
  exact ⟨n, hn, by simpa only [one_div] using hr, hj, hi, he⟩

theorem rejected_trial : ¬accepts S (S).trial ∧ (A 1).accepted = 0 ∧ (A 1).rejected = 1 ∧
    (A 1).iterations = 1 ∧ (A 1).evaluations = 2 ∧ (A 1).work = 3 := by
  have hz : acceleratedProximalGradient F G T 1 1 = 3 / 4 := by
    change acceleratedProximalGradient F G T 1 (0 + 1) = _
    rw [acceleratedProximalGradient_succ, acceleratedExtrapolate_zero, acceleratedProximalGradient_zero,
      grad, smul_zero, sub_zero, prox_abs (by norm_num)]
    norm_num [softThreshold]
  have hr : (S).residual / 2 < (S).trial.residual := by
    simp only [initial, State.trial, hz, mapping]
    norm_num [softThreshold]
  have ha : ¬accepts S (S).trial := fun h => hr.not_ge h.2
  have h : A 1 = (S).reject := step_of_reject (by
    simp only [initial, mapping]
    norm_num [softThreshold]) ha
  rw [h]
  exact ⟨ha, rfl, rfl, rfl, rfl, rfl⟩

theorem zero_residual (n : ℕ) : run F G T 0 1 n = initial F G T 0 1 ∧
    (run F G T 0 1 n).iterations = 0 ∧ (run F G T 0 1 n).work = 1 := by
  suffices h : run F G T 0 1 n = initial F G T 0 1 by rw [h]; exact ⟨rfl, rfl, rfl⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, ih]
    apply step_of_zero
    simp only [initial, mapping]
    norm_num [softThreshold]

local notation "Z" => (fun _ : ℝ => (0 : EReal))

theorem not_arbitrary_solution :
    let u := fun _ : ℕ => (1 : ℝ)
    let sol := minimizers (compositeValue F Z) (effectiveDomain Z)
    0 ∈ sol ∧ (∀ i, u (i + 1) = proximalGradientStep F Z 2 (u i)) ∧
      (∀ k, infDist (u k) sol = 0) ∧ ¬Tendsto u atTop (𝓝 0) := by
  intro u sol
  have hpoly : IsPolyhedralFunction Z := by
    have he : Z = convexIndicator univ := funext fun x => (convexIndicator_of_mem (mem_univ x)).symm
    rw [he, isPolyhedralFunction_convexIndicator_iff]
    simpa using IsPolyhedralSet.halfSpace B 0
  have hp : 0 ∈ sol := ⟨EReal.zero_ne_top, isMinOn_iff.mpr fun y _ => by simp [compositeValue]⟩
  have hstep (i : ℕ) : u (i + 1) = proximalGradientStep F Z 2 (u i) := by
    rw [proximalGradientStep, grad, smul_zero, sub_zero, prox_zero two_pos]
  have hx : u 0 ∈ compositeSublevel F Z 0 :=
    ⟨EReal.zero_ne_top, by simp [compositeValue, halfSquaredDist]⟩
  obtain ⟨_, _, _, hr⟩ := polyhedral_proximalGradient_rate B one_pos strong diff lip
    (isProperFunction_zero _) hpoly hp two_pos (by simp) hx hstep
  refine ⟨hp, hstep, fun k => le_antisymm ?_ infDist_nonneg,
    fun h => one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)⟩
  exact (hr k).2.trans (by simp [compositeValue])

local notation "E" => EuclideanSpace ℝ (Fin 1)
local notation "D" => (0 : E →L[ℝ] ℝ)
local notation "P" => (elasticNetPenalty 1 4 : E → EReal)
local notation "V" => (compositeValue (lassoSmooth D 0) P)
local notation "W" => (fun n : ℕ => (proximalGradientStep (lassoSmooth D 0) P 2)^[n] !₂[3])

private theorem elastic_step (i : ℕ) : W (i + 1) = proximalGradientStep (lassoSmooth D 0) P 2 (W i) :=
  Function.iterate_succ_apply' _ _ _

private theorem elastic_update (w : E) (j : Fin 1) :
    proximalGradientStep (lassoSmooth D 0) P 2 w j = softThreshold 2 (w j) / 9 := by
  rw [proximalGradientStep, prox_elasticNetPenalty one_pos (by norm_num) two_pos,
    (hasGradientAt_lassoSmooth D 0 w).gradient]
  norm_num

theorem elastic_rates (k : ℕ) : W 1 0 = 1 / 9 ∧ V (W k) ≤ (1 / 2) ^ k * 21 ∧
    dist (W k) 0 ≤ Real.sqrt (21 / 2) * Real.sqrt (1 / 2) ^ k := by
  have hp : 0 ∈ minimizers V (effectiveDomain P) := by
    apply (proximalGradientStep_eq_self_iff (convexOn_lassoSmooth D 0) (differentiable_lassoSmooth D 0)
      (isProperFunction_elasticNetPenalty (Fin 1) 1 4)
      (convex_realEpigraph_elasticNetPenalty (Fin 1) zero_le_one (by norm_num : (0 : ℝ) ≤ 4))
      (lowerSemicontinuous_elasticNetPenalty (Fin 1) 1 4) two_pos 0).mp
    exact PiLp.ext fun j => by rw [elastic_update]; norm_num [softThreshold]
  obtain ⟨p, hmin, hr⟩ := elasticNet_proximalGradient_rate D 0 one_pos (by norm_num : (0 : ℝ) < 4)
    two_pos (by simp) (w := W) elastic_step
  have he := (existsUnique_elasticNet_minimizer D 0 one_pos (by norm_num : (0 : ℝ) < 4)).unique hmin hp
  have h₀ : V (W 0) = 21 := by
    have hl : VectorNorm.l1 (Fin 1) (W 0) = 3 := by
      change (∑ i, |W 0 i|) = 3
      norm_num
    rw [compositeValue, elasticNetPenalty, hl]
    norm_num [lassoSmooth, EuclideanSpace.norm_sq_eq]
  have hz : V 0 = 0 := by simp [compositeValue, lassoSmooth, elasticNetPenalty]
  constructor
  · change W (0 + 1) 0 = _
    rw [elastic_step, elastic_update]
    norm_num [softThreshold]
  have h := hr k
  rw [he, h₀, hz] at h
  norm_num at h ⊢
  exact h

end Optimlib.Examples.PolyhedralConvergence

#print axioms Optimlib.gradient_comp_clm
#print axioms Optimlib.lipschitzWith_gradient_comp_clm
#print axioms Optimlib.HasCompositeQuadraticGrowth.proximalGradient_rate
#print axioms Optimlib.HasCompositeQuadraticGrowth.proximalGradient_dist_le
#print axioms Optimlib.HasCompositeQuadraticGrowth.adaptiveRestart_startBound
#print axioms Optimlib.polyhedral_error_bounds
#print axioms Optimlib.polyhedral_proximalGradient_rate
#print axioms Optimlib.polyhedral_restart_bounds
#print axioms Optimlib.elasticNet_proximalGradient_rate
#print axioms Optimlib.Examples.PolyhedralConvergence.sharp_composition
#print axioms Optimlib.Examples.PolyhedralConvergence.strong
#print axioms Optimlib.Examples.PolyhedralConvergence.diff
#print axioms Optimlib.Examples.PolyhedralConvergence.lip
#print axioms Optimlib.Examples.PolyhedralConvergence.convex_f
#print axioms Optimlib.Examples.PolyhedralConvergence.lip_f
#print axioms Optimlib.Examples.PolyhedralConvergence.grad
#print axioms Optimlib.Examples.PolyhedralConvergence.value
#print axioms Optimlib.Examples.PolyhedralConvergence.boundary
#print axioms Optimlib.Examples.PolyhedralConvergence.growth
#print axioms Optimlib.Examples.PolyhedralConvergence.level_bounds
#print axioms Optimlib.Examples.PolyhedralConvergence.orbit
#print axioms Optimlib.Examples.PolyhedralConvergence.abs_rates
#print axioms Optimlib.Examples.PolyhedralConvergence.orbit_tendsto
#print axioms Optimlib.Examples.PolyhedralConvergence.fixed_half
#print axioms Optimlib.Examples.PolyhedralConvergence.common_restart_level
#print axioms Optimlib.Examples.PolyhedralConvergence.mapping
#print axioms Optimlib.Examples.PolyhedralConvergence.adaptive_cost
#print axioms Optimlib.Examples.PolyhedralConvergence.rejected_trial
#print axioms Optimlib.Examples.PolyhedralConvergence.zero_residual
#print axioms Optimlib.Examples.PolyhedralConvergence.not_arbitrary_solution
#print axioms Optimlib.Examples.PolyhedralConvergence.elastic_step
#print axioms Optimlib.Examples.PolyhedralConvergence.elastic_update
#print axioms Optimlib.Examples.PolyhedralConvergence.elastic_rates
