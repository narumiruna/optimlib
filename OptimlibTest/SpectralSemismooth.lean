/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# SOC spectral transfer: a jump, a scalar kink and a sharp order bound
-/

set_option autoImplicit false

noncomputable section

open Filter Metric NormedSpace Set
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.SpectralSemismooth

local notation "Pair" => WithLp 2 (ℝ × ℝ)
local notation "pair" => (WithLp.toLp 2 : ℝ × ℝ → Pair)
local notation "Ray" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))

/-- A scalar jump between two separated spectral values. -/
def jump (s : ℝ) : ℝ := if 0 < s then 1 else 0

theorem jump_strong {a : ℝ} (ha : a ≠ 0) : StronglySemismoothAt jump a := by
  have he : ∀ᶠ t in 𝓝 a, jump t = jump a := by
    rcases ha.lt_or_gt with h | h
    · filter_upwards [Iio_mem_nhds h] with t (ht : t < 0)
      simp [jump, not_lt.mpr ht.le, not_lt.mpr h.le]
    · filter_upwards [Ioi_mem_nhds h] with t ht
      simp [jump, h, show 0 < t from ht]
  have hl : LocallyLipschitzAt jump a := by
    refine ⟨0, _, he, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro b hb c hc
    simp [show jump b = jump a from hb, show jump c = jump a from hc]
  have hd : HasFDerivAt jump (0 : ℝ →L[ℝ] ℝ) a :=
    (hasFDerivAt_const (jump a) a).congr_of_eventuallyEq he
  refine StronglySemismoothAt.of_fderiv hl (fun d => ⟨_,
    hasRightDerivative_fderiv hd.differentiableAt d⟩) ⟨1, zero_lt_one, ?_⟩
  filter_upwards [he.eventually_nhds] with t ht _
  have hd' : HasFDerivAt jump (0 : ℝ →L[ℝ] ℝ) t :=
    (hasFDerivAt_const (jump a) t).congr_of_eventuallyEq ht
  simp [ht.self_of_nhds, hd'.fderiv, sq_nonneg]

theorem jump_not_semismooth : ¬ SemismoothAt jump 0 := by
  intro h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto jump (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    simp [jump, ht]
  have := tendsto_nhds_unique he (h.lipschitz.continuousAt.tendsto.comp ht)
  norm_num [jump] at this

/-- The spectral values -1 and 1 straddle the jump. The local result does
not require even continuity on the intervening interval. -/
theorem jump_separated : StronglySemismoothAt (socSpectralMap jump) (pair (0, 1)) ∧
    ¬ (∀ x : Pair, SemismoothAt (socSpectralMap jump) x) := by
  constructor
  · apply stronglySemismoothAt_socSpectralMap_iff.mpr
    constructor <;> apply jump_strong <;> norm_num [socLambdaMin, socLambdaMax]
  · intro h
    exact jump_not_semismooth (semismooth_socSpectralMap_iff.mp h 0)

/-- Testing only the larger spectral value misses the discontinuity at the smaller one. -/
theorem jump_missing_min :
    StronglySemismoothAt jump (socLambdaMax (pair (1, 1))) ∧
    ¬ SemismoothAt (socSpectralMap jump) (pair (1, 1)) := by
  refine ⟨jump_strong (by norm_num [socLambdaMax]), fun h => ?_⟩
  exact jump_not_semismooth (by
    simpa [socLambdaMin] using (semismoothAt_socSpectralMap_iff.mp h).1)

/-- The same failure is possible at the larger spectral value. -/
theorem jump_missing_max :
    StronglySemismoothAt jump (socLambdaMin (pair (-1, 1))) ∧
    ¬ StronglySemismoothAt (socSpectralMap jump) (pair (-1, 1)) := by
  refine ⟨jump_strong (by norm_num [socLambdaMin]), fun h => ?_⟩
  exact jump_not_semismooth (by
    simpa [socLambdaMax] using (stronglySemismoothAt_socSpectralMap_iff.mp h).2.semismoothAt)

/-- With no vector coordinates, there is only the scalar test. -/
theorem ray_equivalences (f : ℝ → ℝ) (x : Ray) :
    (SemismoothAt (socSpectralMap f) x ↔ SemismoothAt f x.fst) ∧
    (StronglySemismoothAt (socSpectralMap f) x ↔ StronglySemismoothAt f x.fst) := by
  have hx : x.snd = 0 := Subsingleton.elim _ _
  simp [semismoothAt_socSpectralMap_iff, stronglySemismoothAt_socSpectralMap_iff,
    socLambdaMin, socLambdaMax, hx]

local notation "A" => (abs : ℝ → ℝ)

theorem abs_right_zero (d : ℝ) : HasRightDerivative A 0 d |d| := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  simp [smul_eq_mul, abs_mul, abs_of_pos ht, inv_mul_cancel_left₀ ht.ne']

theorem abs_not_smooth : ¬ DifferentiableAt ℝ A 0 := by
  intro h
  have hp := tendsto_nhds_unique (hasRightDerivative_fderiv h 1) (abs_right_zero 1)
  have hn := tendsto_nhds_unique (hasRightDerivative_fderiv h (-1)) (abs_right_zero (-1))
  rw [map_neg, hp] at hn
  norm_num at hn

/-- The scalar error is locally zero, so even order two holds at every point. -/
theorem abs_order_two (a : ℝ) : SemismoothOrderAt A a 2 := by
  have hl : LipschitzWith 1 A := lipschitzWith_one_norm
  have hp (t : ℝ) (ht : 0 < t) : HasFDerivAt A (ContinuousLinearMap.id ℝ ℝ) t := by
    apply (hasFDerivAt_id t).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs using abs_of_pos hs
  have hn (t : ℝ) (ht : t < 0) : HasFDerivAt A (-ContinuousLinearMap.id ℝ ℝ) t := by
    apply (hasFDerivAt_id t).neg.congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds ht] with s hs using abs_of_neg hs
  have hd : RightDifferentiableAt A a := by
    intro d
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · exact ⟨_, hasRightDerivative_fderiv (hn a ha).differentiableAt d⟩
    · exact ⟨_, abs_right_zero d⟩
    · exact ⟨_, hasRightDerivative_fderiv (hp a ha).differentiableAt d⟩
  refine SemismoothOrderAt.of_fderiv (by norm_num)
    (locallyLipschitzAt_of_lipschitzWith hl a) hd ⟨1, zero_lt_one, ?_⟩
  have hside : ∀ᶠ t in 𝓝 a, (0 < t → 0 ≤ a) ∧ (t < 0 → a ≤ 0) := by
    rcases lt_trichotomy a 0 with ha | rfl | ha
    · filter_upwards [Iio_mem_nhds ha] with t (ht : t < 0)
      exact ⟨fun h => (ht.not_gt h).elim, fun _ => ha.le⟩
    · simp
    · filter_upwards [Ioi_mem_nhds ha] with t (ht : 0 < t)
      exact ⟨fun _ => ha.le, fun h => (ht.not_gt h).elim⟩
  filter_upwards [hside] with t ht h
  have he : |t| - |a| - fderiv ℝ A t (t - a) = 0 := by
    rcases lt_trichotomy t 0 with h' | rfl | h'
    · simp [(hn _ h').fderiv, abs_of_neg h', abs_of_nonpos (ht.2 h')]
      ring
    · exact (abs_not_smooth h).elim
    · simp [(hp _ h').fderiv, abs_of_pos h', abs_of_nonneg (ht.1 h')]
  rw [he, norm_zero]
  positivity

/-- Capping order two yields the quadratic bound everywhere. -/
theorem abs_soc_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : WithLp 2 (ℝ × E)) : StronglySemismoothAt (socSpectralMap A) x := by
  simpa only [min_eq_left (by norm_num : (1 : ℝ) ≤ 2)] using
    semismoothOrder_socSpectralMap abs_order_two x

/-- On a nonzero scalar axis the two coincident values still require only
one scalar test, not a neighborhood of differentiability. -/
theorem repeated_axis (f : ℝ → ℝ) :
    StronglySemismoothAt (socSpectralMap f) (pair (2, 0)) ↔ StronglySemismoothAt f 2 := by
  simp [stronglySemismoothAt_socSpectralMap_iff, socLambdaMin, socLambdaMax]

/-- A fractional order transfers unchanged, including at a simple zero value. -/
theorem abs_fractional : SemismoothOrderAt (socSpectralMap A) (pair (1, 1)) (1 / 2) := by
  have h (s : ℝ) := (abs_order_two s).mono (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simpa only [min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] using
    semismoothOrderAt_socSpectralMap (x := pair (1, 1)) (h _) (h _)

/-- The repeated zero eigenvalue retains a scalar kink, even though the
Clarke remainders satisfy a quadratic bound. -/
theorem abs_repeated :
    StronglySemismoothAt (socSpectralMap A) (0 : Pair) ∧
    ¬ DifferentiableAt ℝ (socSpectralMap A) (0 : Pair) := by
  refine ⟨abs_soc_strong _, fun h => ?_⟩
  exact abs_not_smooth (differentiableAt_of_socSpectralMap h (.inl (by simp [socLambdaMin])))

/-- Both transfer directions and the kink also make sense in dimension one. -/
theorem abs_ray :
    (∀ x : Ray, StronglySemismoothAt (socSpectralMap A) x) ∧
    HasRightDerivative (socSpectralMap A) (0 : Ray) (-socUnit _) (socUnit _) ∧
    ¬ SemismoothAt (socSpectralMap jump) (0 : Ray) := by
  refine ⟨stronglySemismooth_socSpectralMap_iff.mpr
    (fun a => (abs_order_two a).mono zero_lt_one (by norm_num)), ?_, fun h => ?_⟩
  · have hd := abs_right_zero (-1)
    have ha : HasRightDerivative A (0 : Ray).fst (socLambdaMin (-socUnit _ : Ray)) 1 := by
      simpa [socLambdaMin, socUnit] using hd
    have hb : HasRightDerivative A (0 : Ray).fst (socLambdaMax (-socUnit _ : Ray)) 1 := by
      simpa [socLambdaMax, socUnit] using hd
    simpa only [one_smul, socFrameMin_add_socFrameMax] using
      hasRightDerivative_socSpectralMap_axis (x := (0 : Ray)) rfl ha hb
  · exact jump_not_semismooth ((ray_equivalences jump 0).1.mp h)

local notation "Triple" => WithLp 2 (ℝ × Pair)

/-- In the plane with scalar coordinate zero, spectral absolute value
has scalar coordinate equal to the Euclidean norm. -/
theorem abs_plane {z : Triple} (hz : z.fst = 0) : (socSpectralMap A z).fst = ‖z‖ := by
  have he : z = WithLp.toLp 2 (0, z.snd) := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext hz rfl
  rw [socSpectralMap, socFrame_linear_combination]
  simp [socLambdaMin, socLambdaMax, hz, abs_of_nonneg (norm_nonneg _)]
  simpa only [WithLp.norm_toLp_snd] using (congrArg norm he).symm

/-- The radial derivative at another unit vector sees the normal component
of the chord. The error is at least half its squared length. -/
theorem abs_chord {x y v : Triple} (hx : x.fst = 0) (hy : y.fst = 0)
    (h₁ : ‖x‖ = 1) (h₂ : ‖y‖ = 1)
    (hd : HasRightDerivative (socSpectralMap A) y (y - x) v) :
    1 / 2 * ‖y - x‖ ^ 2 ≤ ‖socSpectralMap A y - socSpectralMap A x - v‖ := by
  have hf := (WithLp.fstL 2 ℝ ℝ Pair).hasFDerivAt.comp_hasDerivWithinAt _
    (hasRightDerivative_iff.mp hd)
  have hr : HasDerivWithinAt (fun t : ℝ => ‖y + t • (y - x)‖) v.fst (Ici 0) 0 := by
    apply hf.congr_of_eventuallyEq_of_mem _ (by simp)
    exact .of_forall fun t => (abs_plane (z := y + t • (y - x)) (by simp [hx, hy])).symm
  have hl : HasDerivWithinAt (fun t : ℝ => y + t • (y - x)) (y - x) (Ici 0) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).smul_const (y - x)).const_add y
  have he := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (hr.fun_pow 2) hl.norm_sq
  norm_num only [zero_smul, add_zero, inner_sub_right, real_inner_self_eq_norm_sq, h₂] at he
  refine le_trans ?_ (WithLp.norm_fst_le ℝ _)
  rw [WithLp.sub_fst, WithLp.sub_fst, abs_plane hx, abs_plane hy, h₁, h₂, sub_self, zero_sub,
    norm_neg, Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  rw [norm_sub_sq_real, h₁, h₂]
  linarith

/-- A curved path in the plane of the last two coordinates. -/
def circle (t : ℝ) : Triple := WithLp.toLp 2 (0, normalize (pair (1, t)))

theorem circle_unit (t : ℝ) : ‖circle t‖ = 1 := by
  rw [circle, WithLp.norm_toLp_snd]
  exact norm_normalize (by intro h; simpa using congrArg WithLp.fst h)

theorem circle_ne {t : ℝ} (ht : 0 < t) : circle t ≠ circle 0 := by
  intro he
  have hp : 0 < ‖pair (1, t)‖ := norm_pos_iff.mpr
    (by intro h; simpa using congrArg WithLp.fst h)
  have h : (circle t).snd.snd = (circle 0).snd.snd := congrArg (fun p : Triple => p.snd.snd) he
  simp only [circle, NormedSpace.normalize, WithLp.toLp_snd, WithLp.smul_snd, smul_eq_mul,
    mul_zero] at h
  exact (mul_pos (inv_pos.mpr hp) ht).ne' h

theorem circle_limit : Tendsto circle (𝓝[>] 0) (𝓝 (circle 0)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun t => pair (1, t)) (𝓝[>] 0) (𝓝 (pair (1, 0))) :=
    ((WithLp.prod_continuous_toLp 2 ℝ ℝ).tendsto _).comp (tendsto_const_nhds.prodMk_nhds ht)
  have hn : ‖pair (1, 0)‖ ≠ 0 := by simp [WithLp.norm_toLp_fst]
  exact ((WithLp.prod_continuous_toLp 2 ℝ Pair).tendsto _).comp
    (tendsto_const_nhds.prodMk_nhds ((hp.norm.inv₀ hn).smul hp))

/-- Order two holds globally for scalar absolute value. On this SOC the
quadratic estimate is sharp: every order above one fails at the mixed point. -/
theorem abs_order_cap {ρ : ℝ} (hρ : 1 < ρ) :
    StronglySemismoothAt (socSpectralMap A) (circle 0) ∧
    ¬ SemismoothOrderAt (socSpectralMap A) (circle 0) ρ := by
  refine ⟨abs_soc_strong _, fun h => ?_⟩
  obtain ⟨C, _, hb⟩ := (semismoothOrderAt_iff_rightDerivative h.pos h.lipschitz
    h.directional).mp h
  have hp := sub_pos.mpr hρ
  have ht : Tendsto (fun t => C * ‖circle t - circle 0‖ ^ (ρ - 1)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (((circle_limit.sub_const (circle 0)).norm.rpow_const (.inr hp.le)).const_mul C)
  have hbad : (1 / 2 : ℝ) ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards [circle_limit.eventually hb, eventually_mem_nhdsWithin] with t hy (ht : 0 < t)
    obtain ⟨v, hv⟩ := (abs_soc_strong (circle t)).directional (circle t - circle 0)
    have he := (abs_chord rfl rfl (circle_unit 0) (circle_unit t) hv).trans (hy v hv)
    have hd := norm_pos_iff.mpr (sub_ne_zero.mpr (circle_ne ht))
    rw [show 1 + ρ = ρ - 1 + 2 by ring, Real.rpow_add hd, Real.rpow_two, ← mul_assoc C] at he
    exact le_of_mul_le_mul_right he (sq_pos_of_pos hd)
  norm_num at hbad

end Optimlib.Examples.SpectralSemismooth

#print axioms Optimlib.lipschitzWith_socLambdaMin
#print axioms Optimlib.lipschitzWith_socLambdaMax
#print axioms Optimlib.contDiffAt_socSpectralData
#print axioms Optimlib.socSpectralMap_axis_add_smul
#print axioms Optimlib.exists_socSpectralMap_slice
#print axioms Optimlib.differentiableAt_of_socSpectralMap
#print axioms Optimlib.norm_socFrame_combination_le
#print axioms Optimlib.exists_lipschitzOnWith_socSpectralMap

#print axioms Optimlib.socSpectralMap_fderiv_remainder

#print axioms Optimlib.locallyLipschitzAt_socSpectralMap
#print axioms Optimlib.hasRightDerivative_socSpectralMap_axis
#print axioms Optimlib.rightDifferentiableAt_socSpectralMap
#print axioms Optimlib.semismoothAt_socSpectralMap
#print axioms Optimlib.semismoothOrderAt_socSpectralMap
#print axioms Optimlib.semismoothAt_socSpectralMap_iff
#print axioms Optimlib.stronglySemismoothAt_socSpectralMap_iff
#print axioms Optimlib.semismooth_socSpectralMap_iff
#print axioms Optimlib.semismoothOrder_socSpectralMap
#print axioms Optimlib.stronglySemismooth_socSpectralMap_iff

#print axioms Optimlib.Examples.SpectralSemismooth.jump
#print axioms Optimlib.Examples.SpectralSemismooth.jump_strong
#print axioms Optimlib.Examples.SpectralSemismooth.jump_not_semismooth
#print axioms Optimlib.Examples.SpectralSemismooth.jump_separated
#print axioms Optimlib.Examples.SpectralSemismooth.jump_missing_min
#print axioms Optimlib.Examples.SpectralSemismooth.jump_missing_max
#print axioms Optimlib.Examples.SpectralSemismooth.ray_equivalences
#print axioms Optimlib.Examples.SpectralSemismooth.abs_right_zero
#print axioms Optimlib.Examples.SpectralSemismooth.abs_not_smooth
#print axioms Optimlib.Examples.SpectralSemismooth.abs_order_two
#print axioms Optimlib.Examples.SpectralSemismooth.abs_soc_strong
#print axioms Optimlib.Examples.SpectralSemismooth.repeated_axis
#print axioms Optimlib.Examples.SpectralSemismooth.abs_fractional
#print axioms Optimlib.Examples.SpectralSemismooth.abs_repeated
#print axioms Optimlib.Examples.SpectralSemismooth.abs_ray
#print axioms Optimlib.Examples.SpectralSemismooth.abs_plane
#print axioms Optimlib.Examples.SpectralSemismooth.abs_chord
#print axioms Optimlib.Examples.SpectralSemismooth.circle
#print axioms Optimlib.Examples.SpectralSemismooth.circle_unit
#print axioms Optimlib.Examples.SpectralSemismooth.circle_ne
#print axioms Optimlib.Examples.SpectralSemismooth.circle_limit
#print axioms Optimlib.Examples.SpectralSemismooth.abs_order_cap
