module

public import Optimlib.Duality.GapSafe

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K] (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
  {r : ℝ} {p : EuclideanSpace ℝ ι}

noncomputable def lassoScaledGap (r : ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  lassoGap B b r w (lassoScaledResidual B b r w)

theorem lassoScaledGap_nonneg (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    0 ≤ lassoScaledGap B b r w :=
  le_trans (by positivity) (quadratic_le_lassoGap B b hr w (lassoScaledResidual_feasible B b hr w))

theorem lassoObjective_sub_le_lassoScaledGap (hr : 0 < r) (w p : EuclideanSpace ℝ ι) :
    lassoObjective B b r w - lassoObjective B b r p ≤ lassoScaledGap B b r w := by
  have h : 0 ≤ lassoGap B b r p (lassoScaledResidual B b r w) :=
    le_trans (by positivity)
      (quadratic_le_lassoGap B b hr p (lassoScaledResidual_feasible B b hr w))
  unfold lassoScaledGap lassoGap
  unfold lassoGap at h
  linarith only [h]

private theorem lasso_optimal_residual_feasible (hr : 0 < r)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    VectorNorm.linfty ι (B.adjoint (B p - b)) ≤ r := by
  rw [← lasso_dual_feasible_iff B b hr, lasso_dual_eq_objective B b hr hp]
  exact EReal.coe_ne_bot _

private theorem lassoGap_optimal_residual (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    lassoGap B b r w (B p - b) = lassoObjective B b r w - lassoObjective B b r p := by
  have h := lasso_dual_eq_objective B b hr hp
  rw [lasso_dual_eq B b hr, ite_eq_left (lasso_optimal_residual_feasible B b hr hp),
    EReal.coe_eq_coe_iff] at h
  rw [lassoGap, ← h, sub_neg_eq_add]

theorem lasso_residual_sub_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    ‖(B w - b) - (B p - b)‖ ≤
      Real.sqrt (2 * (lassoObjective B b r w - lassoObjective B b r p)) := by
  have h := quadratic_le_lassoGap B b hr w (lasso_optimal_residual_feasible B b hr hp)
  rw [lassoGap_optimal_residual B b hr w hp, norm_sub_rev] at h
  apply Real.le_sqrt_of_sq_le
  linarith only [h]

omit [FiniteDimensional ℝ K] in
theorem lasso_optimal_residual_norm_le (hr : 0 < r)
    (hp : IsMinOn (lassoObjective B b r) univ p) : ‖B p - b‖ ≤ ‖b‖ := by
  have h := isMinOn_univ_iff.mp hp 0
  simp only [lassoObjective, map_zero, zero_sub, norm_neg, mul_zero, add_zero] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith only [h, mul_nonneg hr.le (apply_nonneg (VectorNorm.l1 ι) p)]

private theorem lasso_scale_sub_one_le (hr : 0 < r) {y z : K}
    (hy : VectorNorm.linfty ι (B.adjoint y) ≤ r) :
    max 1 (VectorNorm.linfty ι (B.adjoint z) / r) - 1 ≤ ‖B‖ * ‖z - y‖ / r := by
  have hd : VectorNorm.linfty ι (B.adjoint (z - y)) ≤ ‖B‖ * ‖z - y‖ := by
    have h := B.adjoint.le_opNorm (z - y)
    rw [ContinuousLinearMap.adjoint.norm_map] at h
    exact (pi_norm_le_iff_of_nonneg (x := (B.adjoint (z - y)).ofLp) (by positivity)).mpr
      fun j => (PiLp.norm_apply_le _ j).trans h
  rw [sub_le_iff_le_add, max_le_iff]
  refine ⟨le_add_of_nonneg_left (by positivity), (div_le_iff₀ hr).mpr ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hr.ne', one_mul]
  calc
    _ = VectorNorm.linfty ι (B.adjoint (z - y) + B.adjoint y) := by rw [← map_add, sub_add_cancel]
    _ ≤ _ := (map_add_le_add _ _ _).trans (add_le_add hd hy)

omit [FiniteDimensional ℝ K] in
private theorem norm_inv_smul_sub_le {d : ℝ} (hd : 1 ≤ d) (z y : K) :
    ‖d⁻¹ • z - y‖ ≤ ‖z - y‖ + (d - 1) * ‖y‖ := by
  have hd' := zero_lt_one.trans_le hd
  calc
    _ = ‖d⁻¹ • (z - d • y)‖ := by rw [smul_sub, inv_smul_smul₀ hd'.ne']
    _ ≤ ‖z - d • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hd').le]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hd)
    _ = ‖z - y - (d - 1) • y‖ := by rw [sub_smul, one_smul, sub_sub_sub_cancel_right]
    _ ≤ _ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hd)]

theorem lassoScaledResidual_sub_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    ‖lassoScaledResidual B b r w - (B p - b)‖ ≤ (1 + ‖B‖ * ‖b‖ / r) *
      Real.sqrt (2 * (lassoObjective B b r w - lassoObjective B b r p)) := by
  let s := Real.sqrt (2 * (lassoObjective B b r w - lassoObjective B b r p))
  have hs := lasso_residual_sub_le B b hr w hp
  have hd := lasso_scale_sub_one_le B hr (z := B w - b) (lasso_optimal_residual_feasible B b hr hp)
  have hd' := hd.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (norm_nonneg B)) hr.le)
  unfold lassoScaledResidual
  refine (norm_inv_smul_sub_le (le_max_left 1 _) _ _).trans ?_
  calc
    _ ≤ s + (‖B‖ * s / r) * ‖b‖ := add_le_add hs
      (mul_le_mul hd' (lasso_optimal_residual_norm_le B b hr hp) (norm_nonneg _) (by positivity))
    _ = _ := by unfold s; ring

theorem lassoScaledGap_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    lassoScaledGap B b r w ≤
      (1 + (1 + ‖B‖ * ‖b‖ / r) ^ 2) * (lassoObjective B b r w - lassoObjective B b r p) +
      2 * ‖b‖ * (1 + ‖B‖ * ‖b‖ / r) *
        Real.sqrt (2 * (lassoObjective B b r w - lassoObjective B b r p)) := by
  let e := lassoObjective B b r w - lassoObjective B b r p
  let C := 1 + ‖B‖ * ‖b‖ / r
  let y := lassoScaledResidual B b r w
  let u := B p - b
  let t := C * Real.sqrt (2 * e)
  have he : 0 ≤ e := sub_nonneg.mpr (isMinOn_univ_iff.mp hp w)
  have ht : ‖y - u‖ ≤ t := lassoScaledResidual_sub_le B b hr w hp
  have ht₀ := (norm_nonneg _).trans ht
  have ht₂ : t ^ 2 = C ^ 2 * (2 * e) := by
    unfold t
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hy : ‖y‖ ≤ t + ‖u‖ := by
    simpa only [sub_add_cancel] using norm_add_le_of_le ht (le_refl ‖u‖)
  have hu : ‖u‖ ≤ ‖b‖ := lasso_optimal_residual_norm_le B b hr hp
  have hi : ⟪y, b⟫ - ⟪u, b⟫ ≤ t * ‖b‖ := by
    rw [← inner_sub_left]
    exact (abs_le.mp (abs_real_inner_le_norm _ _)).2.trans
      (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hg : lassoObjective B b r w + (‖u‖ ^ 2 / 2 + ⟪u, b⟫) = e :=
    lassoGap_optimal_residual B b hr w hp
  calc
    _ ≤ e + t ^ 2 / 2 + 2 * ‖b‖ * t := by
      change lassoObjective B b r w + (‖y‖ ^ 2 / 2 + ⟪y, b⟫) ≤ _
      linarith only [hg, hi, pow_le_pow_left₀ (norm_nonneg _) hy 2,
        mul_le_mul_of_nonneg_left hu ht₀]
    _ = _ := by rw [ht₂]; unfold t C e; ring

variable {x : ℕ → EuclideanSpace ℝ ι}

theorem tendsto_lassoScaledGap (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p)
    (hx : Tendsto (fun k => lassoObjective B b r (x k) - lassoObjective B b r p) atTop (𝓝 0)) :
    Tendsto (fun k => lassoScaledGap B b r (x k)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => lassoScaledGap_nonneg B b hr (x k)) (fun k => lassoScaledGap_le B b hr (x k) hp)
  let C := 1 + ‖B‖ * ‖b‖ / r
  simpa only [mul_zero, Real.sqrt_zero, add_zero] using
    (hx.const_mul (1 + C ^ 2)).add ((hx.const_mul 2).sqrt.const_mul (2 * ‖b‖ * C))

theorem eventually_lassoScaledGap_lt (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p)
    (hx : Tendsto (fun k => lassoObjective B b r (x k) - lassoObjective B b r p) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ k in atTop, lassoScaledGap B b r (x k) < ε :=
  (tendsto_lassoScaledGap B b hr hp hx).eventually_lt_const hε

variable [DecidableEq ι]

noncomputable def lassoScreeningScore (r : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  |⟪B (EuclideanSpace.single j 1), lassoScaledResidual B b r w⟫| +
    ‖B (EuclideanSpace.single j 1)‖ * Real.sqrt (2 * lassoScaledGap B b r w)

def lassoScreened (r : ℝ) (w : EuclideanSpace ℝ ι) : Set ι :=
  {j | lassoScreeningScore B b r w j < r}

theorem eq_zero_of_mem_lassoScreened (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) : ∀ j ∈ lassoScreened B b r w, p j = 0 :=
  fun j hj => lasso_gap_safe B b hr w (lassoScaledResidual_feasible B b hr w) j hj hp

theorem lassoScreened_restriction (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    let P := lassoObjective B b r
    let S := {p : EuclideanSpace ℝ ι | ∀ j ∈ lassoScreened B b r w, p j = 0}
    optimalValue P S = optimalValue P univ ∧ minimizers P S = minimizers P univ := by
  intro P S
  obtain ⟨p, hp⟩ := exists_lasso_minimizer B b hr
  have hS : minimizers P univ ⊆ S := fun _ h => eq_zero_of_mem_lassoScreened B b hr w h.2
  have hu : p ∈ minimizers P univ := ⟨mem_univ _, hp⟩
  have hs : p ∈ minimizers P S := ⟨hS hu, fun _ _ => hp (mem_univ _)⟩
  have he := (mem_minimizers_iff_optimalValue.mp hs).2.trans
    (mem_minimizers_iff_optimalValue.mp hu).2.symm
  refine ⟨he, Set.Subset.antisymm ?_ ?_⟩
  · intro q hq
    exact mem_minimizers_iff_optimalValue.mpr
      ⟨mem_univ _, he.symm.trans (mem_minimizers_iff_optimalValue.mp hq).2⟩
  · exact fun _ hq => ⟨hS hq, fun _ _ => hq.2 (mem_univ _)⟩

omit [DecidableEq ι] in
private theorem lasso_correlation_sub_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) (c : K) :
    abs (|⟪c, lassoScaledResidual B b r w⟫| - |⟪c, B p - b⟫|) ≤
      ‖c‖ * Real.sqrt (2 * lassoScaledGap B b r w) := by
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (lasso_dual_distance_le B b hr w (lassoScaledResidual_feasible B b hr w) hp) (norm_nonneg _))

theorem le_lassoScreeningScore (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) (j : ι) :
    |⟪B (EuclideanSpace.single j 1), B p - b⟫| ≤ lassoScreeningScore B b r w j := by
  unfold lassoScreeningScore
  have h := lasso_correlation_sub_le B b hr w hp (B (EuclideanSpace.single j 1))
  linarith only [(abs_le.mp h).1]

theorem lassoScreeningScore_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hp : IsMinOn (lassoObjective B b r) univ p) (j : ι) :
    lassoScreeningScore B b r w j ≤ |⟪B (EuclideanSpace.single j 1), B p - b⟫| +
      2 * ‖B (EuclideanSpace.single j 1)‖ * Real.sqrt (2 * lassoScaledGap B b r w) := by
  unfold lassoScreeningScore
  have h := lasso_correlation_sub_le B b hr w hp (B (EuclideanSpace.single j 1))
  linarith only [(abs_le.mp h).2]

theorem eventually_lassoScreened_eq (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p)
    (hx : Tendsto (fun k => lassoObjective B b r (x k) - lassoObjective B b r p) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, lassoScreened B b r (x k) =
      {j | |⟪B (EuclideanSpace.single j 1), B p - b⟫| < r} := by
  have hg := tendsto_lassoScaledGap B b hr hp hx
  simp only [Set.ext_iff, lassoScreened, Set.mem_ofPred_eq, eventually_all]
  intro j
  let c := B (EuclideanSpace.single j 1)
  have ht : Tendsto (fun k => |⟪c, B p - b⟫| +
      2 * ‖c‖ * Real.sqrt (2 * lassoScaledGap B b r (x k))) atTop (𝓝 |⟪c, B p - b⟫|) := by
    simpa only [mul_zero, Real.sqrt_zero, add_zero] using
      ((hg.const_mul 2).sqrt.const_mul (2 * ‖c‖)).const_add |⟪c, B p - b⟫|
  by_cases h : |⟪c, B p - b⟫| < r
  · filter_upwards [ht.eventually_lt_const h] with k hk
    exact iff_of_true ((lassoScreeningScore_le B b hr (x k) hp j).trans_lt hk) h
  · exact Eventually.of_forall fun k => iff_of_false
      (fun hs => h ((le_lassoScreeningScore B b hr (x k) hp j).trans_lt hs)) h

end Optimlib
