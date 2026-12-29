import Optimlib

/-!
# Semismoothness at a corner and at a fractional power

Positive homogeneity gives exact radial derivatives. Without a local Lipschitz
bound this does not suffice. A `C¹` fractional power separates semismoothness
of order one half from strong semismoothness.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace Optimlib.Examples.Semismooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On each ray the norm has constant slope. -/
theorem norm_right_zero (d : E) : HasRightDerivative (fun z : E => ‖z‖) 0 d ‖d‖ := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le, smul_eq_mul,
    inv_mul_cancel_left₀ ht.ne']

/-- Positive homogeneity determines the radial action at every differentiability point. -/
theorem radial_action {f : E → ℝ} (hh : ∀ (t : ℝ), 0 < t → ∀ z, f (t • z) = t * f z)
    {y : E} (hy : DifferentiableAt ℝ f y) : fderiv ℝ f y y = f y := by
  apply tendsto_nhds_unique (hasRightDerivative_fderiv hy y)
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show y + t • y = (1 + t) • y by rw [add_smul, one_smul], hh _ (by positivity),
    add_mul, one_mul, add_sub_cancel_left, smul_eq_mul, inv_mul_cancel_left₀ ht.ne']

/-- The exact zero error bound at differentiability points passes to the full family. -/
theorem norm_strong : StronglySemismoothAt (fun z : E => ‖z‖) 0 := by
  refine StronglySemismoothAt.of_fderiv (locallyLipschitzAt_of_lipschitzWith
    LipschitzWith.id.norm 0) (fun d => ⟨_, norm_right_zero d⟩) ⟨1, zero_lt_one, ?_⟩
  apply Eventually.of_forall
  intro y hy
  have he := radial_action (fun t ht z => (norm_smul t z).trans
    (by rw [Real.norm_of_nonneg ht.le])) hy
  simp [he]

/-- Even at the corner, every moving Jacobian action tends to the same radial limit. -/
theorem norm_moving_action (d : E) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 d,
      ∀ V ∈ clarkeJacobian (fun z : E => ‖z‖) (a.1 • a.2), dist (V a.2) ‖d‖ < ε := by
  simpa only [zero_add] using norm_strong.semismoothAt.hadamard (norm_right_zero d) ε hε

/-- Recover semismoothness from the moving-action test, including when `E` is trivial. -/
theorem norm_via_hadamard [FiniteDimensional ℝ E] : SemismoothAt (fun z : E => ‖z‖) 0 := by
  apply semismoothAt_iff_hadamard.mpr
  refine ⟨locallyLipschitzAt_of_lipschitzWith LipschitzWith.id.norm 0,
    fun d => ⟨_, norm_right_zero d, ?_⟩⟩
  simpa only [zero_add] using norm_moving_action d

/-- Subtraction preserves semismoothness but independently chosen Clarke selections
need not subtract to a selection of the difference. -/
theorem cancellation : StronglySemismoothAt (fun y : ℝ => ‖y‖ - ‖y‖) 0 ∧
    ∃ V ∈ clarkeJacobian (fun z : ℝ => ‖z‖) 0, ∃ W ∈ clarkeJacobian (fun z : ℝ => ‖z‖) 0,
      V - W ∉ clarkeJacobian (fun y : ℝ => ‖y‖ - ‖y‖) 0 := by
  have hn := norm_strong (E := ℝ)
  obtain ⟨V, hV, hv⟩ := (norm_right_zero (1 : ℝ)).exists_mem_clarkeJacobian hn.lipschitz
  obtain ⟨W, hW, hw⟩ := (norm_right_zero (-1 : ℝ)).exists_mem_clarkeJacobian hn.lipschitz
  refine ⟨hn.sub hn, V, hV, W, hW, fun h => ?_⟩
  have hl : LipschitzWith 0 (fun y : ℝ => ‖y‖ - ‖y‖) := by
    exact LipschitzWith.of_dist_le_mul fun _ _ => by simp
  have he := clarkeJacobian_norm_le hl.lipschitzOnWith (univ_mem (f := 𝓝 0)) h
  have hVW : V = W := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  norm_num [← hVW, hv] at hw

/-- The derivative on the vertical ray changes discontinuously with the direction. -/
def spike (z : ℝ × ℝ) : ℝ := if z.1 = 0 then z.2 else 0

theorem spike_homogeneous (t : ℝ) (ht : 0 < t) (z : ℝ × ℝ) : spike (t • z) = t * spike z := by
  simp [spike, ht.ne', mul_ite]

theorem spike_right (d : ℝ × ℝ) : HasRightDerivative spike 0 d (spike d) := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [zero_add, spike_homogeneous t ht, show spike 0 = 0 by simp [spike], sub_zero,
    smul_eq_mul, inv_mul_cancel_left₀ ht.ne']

/-- All right derivatives exist and classical derivative errors vanish. The moving
slope along `(t, 1)` is zero rather than one, ruling out local Lipschitz continuity. -/
theorem spike_counterexample : RightDifferentiableAt spike 0 ∧
    (∀ y, DifferentiableAt ℝ spike y → spike y - spike 0 - fderiv ℝ spike y y = 0) ∧
    ¬ LocallyLipschitzAt spike 0 ∧ ¬ SemismoothAt spike 0 := by
  have hn : ¬ LocallyLipschitzAt spike 0 := by
    intro hl
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    have h := ((spike_right (0, 1)).hadamard hl).comp
      (tendsto_id.prodMk (ht.prodMk_nhds (tendsto_const_nhds (x := (1 : ℝ)))))
    have he : spike (0, 1) = 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds
      filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
      simp [spike, ht.ne']
    norm_num [spike] at he
  refine ⟨fun d => ⟨_, spike_right d⟩, fun y hy => ?_, hn, fun h => hn h.lipschitz⟩
  rw [radial_action spike_homogeneous hy, show spike 0 = 0 by simp [spike], sub_zero, sub_self]

/-- The positive-part power `max(x, 0)^(3/2)`, written using the real square root. -/
def rootPower (x : ℝ) := x * Real.sqrt x

theorem rootPower_derivative (x : ℝ) : HasDerivAt rootPower (3 / 2 * Real.sqrt x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sqrt_eq_zero_of_nonpos hx.le, mul_zero]
    apply (hasDerivAt_const x 0).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hx] with y hy
    simp [rootPower, Real.sqrt_eq_zero_of_nonpos hy.le]
  · rw [Real.sqrt_zero, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht := Real.continuous_sqrt.continuousAt (x := 0) |>.continuousWithinAt
      (s := {0}ᶜ)
    apply Tendsto.congr' _ (by simpa using ht.tendsto)
    filter_upwards [eventually_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp [rootPower, inv_mul_cancel_left₀ hy]
  · have h := (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_sqrt hx.ne')
    have hs := Real.sqrt_pos_of_pos hx
    rw [show 3 / 2 * Real.sqrt x = 1 * Real.sqrt x + x * (1 / (2 * Real.sqrt x)) by
      field_simp
      nlinarith [Real.sq_sqrt hx.le]]
    exact h

theorem rootPower_smooth : ContDiff ℝ 1 rootPower := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x => (rootPower_derivative x).differentiableAt, ?_⟩
  rw [show deriv rootPower = _ from funext fun x => (rootPower_derivative x).deriv]
  exact continuous_const.mul Real.continuous_sqrt

theorem rootPower_remainder (y : ℝ) :
    ‖rootPower y - rootPower 0 - fderiv ℝ rootPower y (y - 0)‖ =
      1 / 2 * (|y| * Real.sqrt y) := by
  rw [(rootPower_derivative y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    sub_zero, smul_eq_mul, show rootPower 0 = 0 by simp [rootPower], sub_zero,
    show rootPower y - y * (3 / 2 * Real.sqrt y) = -(1 / 2 * (y * Real.sqrt y)) by
      unfold rootPower; ring, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg y), abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]

/-- The power has a uniform bound of order one half. -/
theorem rootPower_half : SemismoothOrderAt rootPower 0 (1 / 2) := by
  have hs := semismoothAt_of_contDiffAt (rootPower_smooth.contDiffAt (x := 0))
  refine SemismoothOrderAt.of_fderiv (by norm_num) hs.lipschitz hs.directional
    ⟨1 / 2, by norm_num, Eventually.of_forall fun y _ => ?_⟩
  rw [rootPower_remainder, sub_zero, Real.norm_eq_abs,
    Real.rpow_add_of_nonneg (abs_nonneg _) zero_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.rpow_one, ← Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_abs_self y)) (abs_nonneg _)) (by norm_num)

/-- A quadratic remainder would force `1/2 ≤ C * √y` as `y` decreases to zero. -/
theorem rootPower_not_strong : ¬ StronglySemismoothAt rootPower 0 := by
  intro h
  obtain ⟨C, _, hC⟩ := h.quadratic
  have hlim : Tendsto (fun y => C * Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hfalse : (1 / 2 : ℝ) ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin, hC.filter_mono nhdsWithin_le_nhds]
      with y (hy : 0 < y) hb
    have hd := (rootPower_derivative y).differentiableAt
    have hle := hb _ (bJacobian_subset_clarkeJacobian _ _ (fderiv_mem_bJacobian hd))
    rw [rootPower_remainder, sub_zero, Real.norm_eq_abs, abs_of_pos hy] at hle
    apply (mul_le_mul_iff_left₀ (mul_pos hy (Real.sqrt_pos_of_pos hy))).mp
    refine hle.trans_eq ?_
    rw [show C * Real.sqrt y * (y * Real.sqrt y) = C * y * Real.sqrt y ^ 2 by ring,
      Real.sq_sqrt hy.le, sq, mul_assoc]
  norm_num at hfalse

/-- Adding the norm corner preserves the half-order bound and does not improve it to order one. -/
theorem corner_plus_half : SemismoothOrderAt (fun y => ‖y‖ + rootPower y) 0 (1 / 2) ∧
    ¬ StronglySemismoothAt (fun y => ‖y‖ + rootPower y) 0 := by
  have hn := norm_strong (E := ℝ)
  refine ⟨(hn.mono (σ := 1 / 2) (by norm_num) (by norm_num)).add rootPower_half, ?_⟩
  intro h
  apply rootPower_not_strong
  simpa only [add_sub_cancel_left] using h.sub hn

/-- The missing Lipschitz condition on the derivative is essential for the quadratic rule. -/
theorem rootPower_derivative_not_locally_lipschitz :
    ¬ LocallyLipschitzAt (fderiv ℝ rootPower) 0 := by
  intro hl
  exact rootPower_not_strong (stronglySemismoothAt_of_contDiffAt rootPower_smooth.contDiffAt hl)

/-- Even a strongly semismooth outer norm cannot restore the missing order. -/
theorem composition_separates_orders : SemismoothAt (fun z => ‖rootPower z‖) 0 ∧
    ¬ StronglySemismoothAt (fun z => ‖rootPower z‖) 0 := by
  have hn : StronglySemismoothAt (fun x : ℝ => ‖x‖) (rootPower 0) := by
    simpa [rootPower] using (norm_strong (E := ℝ))
  refine ⟨hn.semismoothAt.comp_contDiffAt rootPower_smooth.contDiffAt, ?_⟩
  have he : (fun z => ‖rootPower z‖) = rootPower := by
    funext z
    apply Real.norm_of_nonneg
    rcases le_total z 0 with hz | hz
    · simp [rootPower, Real.sqrt_eq_zero_of_nonpos hz]
    exact mul_nonneg hz (Real.sqrt_nonneg z)
  rw [he]
  exact rootPower_not_strong

/-- With a polynomial inner map the quadratic composition and linear combination
rules apply at the same nonsmooth point. -/
theorem curved_corner : StronglySemismoothAt (fun y : ℝ => ‖y + y * y‖ - (2 : ℝ) • ‖y‖) 0 := by
  let g (y : ℝ) := y + y * y
  have hg : ContDiffAt ℝ 2 g 0 := contDiffAt_id.add (contDiffAt_id.mul contDiffAt_id)
  have hd : ContDiffAt ℝ 1 (fderiv ℝ g) 0 := hg.fderiv_right (by norm_num)
  have hn : StronglySemismoothAt (fun y : ℝ => ‖y‖) (g 0) := by simpa [g] using (norm_strong (E := ℝ))
  have h := hn.comp_contDiffAt (hg.of_le (by norm_num)) hd.exists_lipschitzOnWith
  exact h.sub ((norm_strong (E := ℝ)).const_smul 2)

end Optimlib.Examples.Semismooth

#print axioms Optimlib.LocallyLipschitzAt
#print axioms Optimlib.locallyLipschitzAt_of_lipschitzWith
#print axioms Optimlib.LocallyLipschitzAt.continuousAt
#print axioms Optimlib.LocallyLipschitzAt.eventually
#print axioms Optimlib.HasRightDerivative
#print axioms Optimlib.RightDifferentiableAt
#print axioms Optimlib.hasRightDerivative_iff
#print axioms Optimlib.hasRightDerivative_fderiv
#print axioms Optimlib.HasRightDerivative.hadamard
#print axioms Optimlib.SemismoothAt
#print axioms Optimlib.SemismoothOrderAt
#print axioms Optimlib.StronglySemismoothAt
#print axioms Optimlib.StronglySemismoothAt.quadratic
#print axioms Optimlib.SemismoothOrderAt.quadratic
#print axioms Optimlib.SemismoothOrderAt.mono
#print axioms Optimlib.SemismoothOrderAt.semismoothAt
#print axioms Optimlib.clarkeJacobian_remainder_of_fderiv
#print axioms Optimlib.SemismoothAt.of_fderiv
#print axioms Optimlib.SemismoothOrderAt.of_fderiv
#print axioms Optimlib.StronglySemismoothAt.of_fderiv
#print axioms Optimlib.SemismoothAt.hadamard
#print axioms Optimlib.semismoothAt_iff_hadamard
#print axioms Optimlib.LocallyLipschitzAt.comp
#print axioms Optimlib.semismoothAt_of_contDiffAt
#print axioms Optimlib.stronglySemismoothAt_of_contDiffAt
#print axioms Optimlib.hasRightDerivative_comp_iff
#print axioms Optimlib.SemismoothAt.comp_remainder
#print axioms Optimlib.StronglySemismoothAt.comp_remainder
#print axioms Optimlib.SemismoothAt.comp_contDiffAt
#print axioms Optimlib.StronglySemismoothAt.comp_contDiffAt
#print axioms Optimlib.eventually_slope_bound_of_clarkeJacobian
#print axioms Optimlib.SemismoothAt.linearCombination
#print axioms Optimlib.SemismoothOrderAt.linearCombination
#print axioms Optimlib.SemismoothAt.add
#print axioms Optimlib.SemismoothOrderAt.add
#print axioms Optimlib.SemismoothAt.sub
#print axioms Optimlib.SemismoothOrderAt.sub
#print axioms Optimlib.SemismoothAt.const_smul
#print axioms Optimlib.SemismoothOrderAt.const_smul
#print axioms Optimlib.Examples.Semismooth.norm_right_zero
#print axioms Optimlib.Examples.Semismooth.radial_action
#print axioms Optimlib.Examples.Semismooth.norm_strong
#print axioms Optimlib.Examples.Semismooth.norm_moving_action
#print axioms Optimlib.Examples.Semismooth.norm_via_hadamard
#print axioms Optimlib.Examples.Semismooth.cancellation
#print axioms Optimlib.Examples.Semismooth.spike
#print axioms Optimlib.Examples.Semismooth.spike_homogeneous
#print axioms Optimlib.Examples.Semismooth.spike_right
#print axioms Optimlib.Examples.Semismooth.spike_counterexample
#print axioms Optimlib.Examples.Semismooth.rootPower
#print axioms Optimlib.Examples.Semismooth.rootPower_derivative
#print axioms Optimlib.Examples.Semismooth.rootPower_smooth
#print axioms Optimlib.Examples.Semismooth.rootPower_remainder
#print axioms Optimlib.Examples.Semismooth.rootPower_half
#print axioms Optimlib.Examples.Semismooth.rootPower_not_strong
#print axioms Optimlib.Examples.Semismooth.corner_plus_half
#print axioms Optimlib.Examples.Semismooth.rootPower_derivative_not_locally_lipschitz
#print axioms Optimlib.Examples.Semismooth.composition_separates_orders
#print axioms Optimlib.Examples.Semismooth.curved_corner
