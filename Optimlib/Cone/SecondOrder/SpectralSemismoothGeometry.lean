/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Spectral
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# Scalar slices and local Lipschitz bounds for SOC spectral maps

On the scalar axis no unit vector is needed. Near that axis the difference
between the two function values cancels the singularity of normalization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Metric NormedSpace Set
open scoped ENat NNReal Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

variable {f : ℝ → ℝ} {x : WithLp 2 (ℝ × E)}

omit [InnerProductSpace ℝ E] in
private theorem norm_lambda_sub (y z : V) :
    ‖socLambdaMin y - socLambdaMin z‖ ≤ 2 * ‖y - z‖ ∧
    ‖socLambdaMax y - socLambdaMax z‖ ≤ 2 * ‖y - z‖ := by
  have h₁ : ‖y.fst - z.fst‖ ≤ ‖y - z‖ := WithLp.norm_fst_le ℝ (y - z)
  have h₂ : ‖‖y.snd‖ - ‖z.snd‖‖ ≤ ‖y - z‖ := by
    rw [Real.norm_eq_abs]
    exact (abs_norm_sub_norm_le _ _).trans (WithLp.norm_snd_le ℝ (y - z))
  rw [two_mul]
  constructor
  · unfold socLambdaMin
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
  · unfold socLambdaMax
    rw [add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

omit [InnerProductSpace ℝ E] in
/-- A dimension-independent Lipschitz bound for the smaller spectral value. -/
theorem lipschitzWith_socLambdaMin : LipschitzWith 2 (socLambdaMin (E := E)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun y z => ?_
  simpa using (norm_lambda_sub y z).1

omit [InnerProductSpace ℝ E] in
/-- A dimension-independent Lipschitz bound for the larger spectral value. -/
theorem lipschitzWith_socLambdaMax : LipschitzWith 2 (socLambdaMax (E := E)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun y z => ?_
  simpa using (norm_lambda_sub y z).2

/-- Off the axis, the two spectral values and the corresponding frames are smooth. -/
theorem contDiffAt_socSpectralData (hx : x.snd ≠ 0) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n socLambdaMin x ∧ ContDiffAt ℝ n socLambdaMax x ∧
      ContDiffAt ℝ n (fun y : V => socFrameMin (normalize y.snd)) x ∧
      ContDiffAt ℝ n (fun y : V => socFrameMax (normalize y.snd)) x := by
  have ht : ContDiffAt ℝ n (fun y : V => y.fst) x :=
    (WithLp.fstL 2 ℝ ℝ E).contDiff.contDiffAt
  have hv : ContDiffAt ℝ n (fun y : V => y.snd) x :=
    (WithLp.sndL 2 ℝ ℝ E).contDiff.contDiffAt
  have hr := hv.norm ℝ hx
  have hu : ContDiffAt ℝ n (fun y : V => normalize y.snd) x :=
    (hr.inv (norm_ne_zero_iff.mpr hx)).smul hv
  have hc : ContDiffAt ℝ n (fun _ : V => (1 : ℝ)) x := contDiffAt_const
  have hp : ContDiff ℝ n (fun p : ℝ × E => WithLp.toLp 2 p) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff
  have hh : ContDiffAt ℝ n (fun _ : V => (1 / 2 : ℝ)) x := contDiffAt_const
  exact ⟨ht.sub hr, ht.add hr, hh.smul (hp.contDiffAt.comp x (hc.prodMk hu.neg)),
    hh.smul (hp.contDiffAt.comp x (hc.prodMk hu))⟩

/-- From an axial point, the frame along a positive ray is fixed. -/
theorem socSpectralMap_axis_add_smul (f : ℝ → ℝ) (hx : x.snd = 0)
    (d : V) {t : ℝ} (ht : 0 < t) :
    socSpectralMap f (x + t • d) =
      f (x.fst + t * socLambdaMin d) • socFrameMin (normalize d.snd) +
      f (x.fst + t * socLambdaMax d) • socFrameMax (normalize d.snd) := by
  simp only [socSpectralMap, socLambdaMin, socLambdaMax, WithLp.add_fst, WithLp.add_snd,
    WithLp.smul_fst, WithLp.smul_snd, hx, zero_add, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg ht.le, normalize_smul_of_pos ht, mul_sub, mul_add, ← add_sub_assoc,
    ← add_assoc]

/-- Vary a single spectral value along a line. On the axis use the scalar
direction, which also works when the vector space is zero-dimensional. -/
theorem exists_socSpectralMap_slice (f : ℝ → ℝ) {a : ℝ}
    (ha : a = socLambdaMin x ∨ a = socLambdaMax x) :
    ∃ u : V, u.fst ≠ 0 ∧ ‖u‖ ≤ 1 ∧ ∀ t : ℝ,
      socSpectralMap f (x + (t - a) • u) = socSpectralMap f x + (f t - f a) • u := by
  by_cases hx : x.snd = 0
  · have ha' : a = x.fst := by simpa [socLambdaMin, socLambdaMax, hx] using ha
    refine ⟨socUnit E, one_ne_zero, ?_, fun t => ?_⟩
    · simp [socUnit, WithLp.norm_toLp_fst]
    rw [socSpectralMap_of_snd_eq_zero f _ (by simp [hx, socUnit]),
      socSpectralMap_of_snd_eq_zero f x hx]
    apply WithLp.ofLp_injective 2
    simp [socUnit, ha']
  let w := normalize x.snd
  have hw : ‖w‖ = 1 := norm_normalize hx
  rcases ha with rfl | rfl
  · refine ⟨socFrameMin w, by norm_num [socFrameMin], ?_, fun t => ?_⟩
    · nlinarith [norm_socFrameMin_sq hw]
    have he : x + (t - socLambdaMin x) • socFrameMin w =
        t • socFrameMin w + socLambdaMax x • socFrameMax w := by
      nth_rw 1 [soc_spectral_decomposition x]
      dsimp [w]
      module
    rw [he, socSpectralMap_frame f hw, socSpectralMap]
    dsimp [w]
    module
  · refine ⟨socFrameMax w, by norm_num [socFrameMax], ?_, fun t => ?_⟩
    · nlinarith [norm_socFrameMax_sq hw]
    have he : x + (t - socLambdaMax x) • socFrameMax w =
        socLambdaMin x • socFrameMin w + t • socFrameMax w := by
      nth_rw 1 [soc_spectral_decomposition x]
      dsimp [w]
      module
    rw [he, socSpectralMap_frame f hw, socSpectralMap]
    dsimp [w]
    module

/-- Differentiability of the spectral map forces differentiability at each
scalar value, including an eigenvalue of multiplicity two. -/
theorem differentiableAt_of_socSpectralMap (hd : DifferentiableAt ℝ (socSpectralMap f) x)
    {a : ℝ} (ha : a = socLambdaMin x ∨ a = socLambdaMax x) : DifferentiableAt ℝ f a := by
  obtain ⟨u, hu, _, h⟩ := exists_socSpectralMap_slice f ha
  let p := fun t : ℝ => x + (t - a) • u
  have hp : DifferentiableAt ℝ p a := by unfold p; fun_prop
  have hd' : DifferentiableAt ℝ (socSpectralMap f) (p a) := by simpa [p] using hd
  have hg := (WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp a (hd'.comp a hp)
  have he : f = fun t => f a + ((socSpectralMap f (p t)).fst -
      (socSpectralMap f x).fst) / u.fst := by
    ext t
    simp only [p, h, WithLp.add_fst, WithLp.smul_fst, smul_eq_mul, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hu, add_sub_cancel]
  rw [he]
  exact ((hg.sub_const _).div_const _).const_add _

private theorem norm_unit_le (v : E) : ‖normalize v‖ ≤ 1 := by
  by_cases hv : v = 0
  · simp [hv]
  exact (norm_normalize hv).le

/-- Combining the two possibly repeated values does not enlarge their sum norm. -/
theorem norm_socFrame_combination_le (v : E) (a b : ℝ) :
    ‖a • socFrameMin (normalize v) + b • socFrameMax (normalize v)‖ ≤ ‖a‖ + ‖b‖ := by
  have hb (w : E) (hw : ‖w‖ ≤ 1) : ‖socFrameMax w‖ ≤ 1 := by
    have h := WithLp.prod_norm_sq_eq_of_L2 (socFrameMax w)
    norm_num [socFrameMax, norm_smul] at h ⊢
    nlinarith [norm_nonneg w]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, ← socFrameMax_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ (by simpa using norm_unit_le v))
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hb _ (norm_unit_le v))

private theorem norm_mul_normalize_sub_le (v w : E) :
    ‖w‖ * ‖normalize v - normalize w‖ ≤ 2 * ‖v - w‖ := by
  have he : ‖w‖ • (normalize v - normalize w) =
      (v - w) - (‖v‖ - ‖w‖) • normalize v := by
    rw [smul_sub, sub_smul, norm_smul_normalize, norm_smul_normalize]
    abel
  rw [← Real.norm_of_nonneg (norm_nonneg w), ← norm_smul, he, two_mul]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (norm_unit_le _)).trans
    (abs_norm_sub_norm_le _ _)

private theorem norm_frame_diff_le (u v : E) (a b : ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hgap : ‖b - a‖ ≤ K * ‖v‖) :
    ‖a • socFrameMin (normalize u) + b • socFrameMax (normalize u) -
      (a • socFrameMin (normalize v) + b • socFrameMax (normalize v))‖ ≤ K * ‖u - v‖ := by
  have he : a • socFrameMin (normalize u) + b • socFrameMax (normalize u) -
      (a • socFrameMin (normalize v) + b • socFrameMax (normalize v)) =
      WithLp.toLp 2 (0, ((b - a) / 2) • (normalize u - normalize v)) := by
    rw [socFrame_linear_combination, socFrame_linear_combination]
    apply WithLp.ofLp_injective 2
    simp [smul_sub]
  rw [he, WithLp.norm_toLp_snd, norm_smul, norm_div, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    _ ≤ K * ‖v‖ / 2 * ‖normalize u - normalize v‖ :=
      mul_le_mul_of_nonneg_right (by gcongr) (norm_nonneg _)
    _ = K / 2 * (‖v‖ * ‖normalize u - normalize v‖) := by ring
    _ ≤ K / 2 * (2 * ‖u - v‖) := by
      apply mul_le_mul_of_nonneg_left (norm_mul_normalize_sub_le u v)
      positivity
    _ = _ := by ring

variable {K L : ℝ≥0} {s t : Set ℝ}

omit [InnerProductSpace ℝ E] in
private theorem exists_spectral_gap_bound
    (hmin : LipschitzOnWith K f s) (hs : s ∈ 𝓝 (socLambdaMin x))
    (hmax : LipschitzOnWith L f t) (ht : t ∈ 𝓝 (socLambdaMax x)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ y in 𝓝 x,
      ‖f (socLambdaMax y) - f (socLambdaMin y)‖ ≤ M * ‖y.snd‖ := by
  have ha : ContinuousAt socLambdaMin x := lipschitzWith_socLambdaMin.continuous.continuousAt
  have hb : ContinuousAt socLambdaMax x := lipschitzWith_socLambdaMax.continuous.continuousAt
  by_cases hx : x.snd = 0
  · have hs' : s ∈ 𝓝 (socLambdaMax x) := by
      simpa [socLambdaMin, socLambdaMax, hx] using hs
    refine ⟨K * 2, by positivity, ?_⟩
    filter_upwards [ha.preimage_mem_nhds hs, hb.preimage_mem_nhds hs'] with y h₁ h₂
    refine (hmin.norm_sub_le h₂ h₁).trans ?_
    rw [show socLambdaMax y - socLambdaMin y = 2 * ‖y.snd‖ by
          unfold socLambdaMax socLambdaMin; ring, Real.norm_of_nonneg (by positivity), mul_assoc]
  · let g := fun y : V => ‖f (socLambdaMax y) - f (socLambdaMin y)‖
    have hg : ContinuousAt g x :=
      (((hmax.continuousOn.continuousAt ht).comp hb).sub
        ((hmin.continuousOn.continuousAt hs).comp ha)).norm
    let M := (g x + 1) / ‖x.snd‖
    have hp := norm_pos_iff.mpr hx
    refine ⟨M, by unfold M g; positivity, ?_⟩
    have hu : ContinuousAt (fun y : V => M * ‖y.snd‖) x :=
      continuousAt_const.mul (WithLp.continuous_snd 2 ℝ E).continuousAt.norm
    exact (hg.eventually_lt hu (by
      dsimp [M]
      rw [div_mul_cancel₀ _ hp.ne']
      exact lt_add_one _)).mono fun _ h => h.le

/-- Lipschitz neighborhoods of the two values suffice, even if they are
disjoint. No global bound is imposed on the scalar function. -/
theorem exists_lipschitzOnWith_socSpectralMap
    (hmin : LipschitzOnWith K f s) (hs : s ∈ 𝓝 (socLambdaMin x))
    (hmax : LipschitzOnWith L f t) (ht : t ∈ 𝓝 (socLambdaMax x)) :
    ∃ C : ℝ≥0, ∃ U ∈ 𝓝 x, LipschitzOnWith C (socSpectralMap f) U := by
  obtain ⟨M, hM, hg⟩ := exists_spectral_gap_bound hmin hs hmax ht
  have ha : ContinuousAt socLambdaMin x := lipschitzWith_socLambdaMin.continuous.continuousAt
  have hb : ContinuousAt socLambdaMax x := lipschitzWith_socLambdaMax.continuous.continuousAt
  have hU : ∀ᶠ y in 𝓝 x, socLambdaMin y ∈ s ∧ socLambdaMax y ∈ t ∧
      ‖f (socLambdaMax y) - f (socLambdaMin y)‖ ≤ M * ‖y.snd‖ :=
    (eventually_mem_set.mpr (ha.preimage_mem_nhds hs)).and
      ((eventually_mem_set.mpr (hb.preimage_mem_nhds ht)).and hg)
  refine ⟨⟨K * 2 + L * 2 + M, by positivity⟩, _, hU, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro y hy z hz
  have h₁ := (hmin.norm_sub_le hy.1 hz.1).trans
    (mul_le_mul_of_nonneg_left (norm_lambda_sub y z).1 K.coe_nonneg)
  have h₂ := (hmax.norm_sub_le hy.2.1 hz.2.1).trans
    (mul_le_mul_of_nonneg_left (norm_lambda_sub y z).2 L.coe_nonneg)
  have h₃ := (norm_frame_diff_le y.snd z.snd _ _ hM hz.2.2).trans
    (mul_le_mul_of_nonneg_left (WithLp.norm_snd_le ℝ (y - z)) hM)
  let p := f (socLambdaMin z) • socFrameMin (normalize y.snd) +
    f (socLambdaMax z) • socFrameMax (normalize y.snd)
  refine (norm_sub_le_norm_sub_add_norm_sub _ p _).trans ?_
  change _ ≤ ((K : ℝ) * 2 + L * 2 + M) * ‖y - z‖
  rw [add_mul, add_mul, mul_assoc, mul_assoc (L : ℝ)]
  refine add_le_add ?_ h₃
  unfold socSpectralMap p
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul]
  exact (norm_socFrame_combination_le _ _ _).trans (add_le_add h₁ h₂)

end Optimlib
