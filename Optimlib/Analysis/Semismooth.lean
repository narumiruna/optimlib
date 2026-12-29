/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.GeneralizedJacobian
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {f : E → F} {x d : E} {v : F} {ρ : ℝ}

def LocallyLipschitzAt (f : E → F) (x : E) : Prop :=
  ∃ K : ℝ≥0, ∃ s ∈ 𝓝 x, LipschitzOnWith K f s

theorem locallyLipschitzAt_of_lipschitzWith {K : ℝ≥0} (h : LipschitzWith K f) (x : E) :
    LocallyLipschitzAt f x :=
  ⟨K, univ, univ_mem, h.lipschitzOnWith⟩

theorem LocallyLipschitzAt.continuousAt (hl : LocallyLipschitzAt f x) : ContinuousAt f x := by
  obtain ⟨_, _, hs, h⟩ := hl
  exact h.continuousOn.continuousAt hs

theorem LocallyLipschitzAt.eventually (hl : LocallyLipschitzAt f x) :
    ∀ᶠ y in 𝓝 x, LocallyLipschitzAt f y := by
  obtain ⟨K, s, hs, h⟩ := hl
  filter_upwards [eventually_eventually_nhds.mpr hs] with y hy
  exact ⟨K, s, hy, h⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def HasRightDerivative (f : E → F) (x d : E) (v : F) : Prop :=
  Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • d) - f x)) (𝓝[>] 0) (𝓝 v)

def RightDifferentiableAt (f : E → F) (x : E) : Prop :=
  ∀ d, ∃ v, HasRightDerivative f x d v

theorem hasRightDerivative_iff : HasRightDerivative f x d v ↔
    HasDerivWithinAt (fun t : ℝ => f (x + t • d)) v (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  simp only [HasRightDerivative, funext (slope_def_module _ _), sub_zero, zero_smul, add_zero]

theorem hasRightDerivative_fderiv (hf : DifferentiableAt ℝ f x) (d : E) :
    HasRightDerivative f x d (fderiv ℝ f x d) :=
  hasRightDerivative_iff.mpr (HasDerivAt.hasDerivWithinAt (hf.hasFDerivAt.hasLineDerivAt d))

private theorem tendsto_displacement (x d : E) :
    Tendsto (fun a : ℝ × E => x + a.1 • a.2) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 x) := by
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  simpa only [zero_smul, add_zero] using (tendsto_const_nhds (x := x)).add (ht.smul tendsto_snd)

theorem HasRightDerivative.hadamard (hd : HasRightDerivative f x d v) (hl : LocallyLipschitzAt f x) :
    Tendsto (fun a : ℝ × E => a.1⁻¹ • (f (x + a.1 • a.2) - f x))
      (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 v) := by
  obtain ⟨K, s, hs, hK⟩ := hl
  apply (Tendsto.comp hd tendsto_fst).congr_dist
  have ht : Tendsto Prod.fst (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 0) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have h₁ : Tendsto (fun a : ℝ × E => x + a.1 • d) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))
  have h₂ : Tendsto (fun a : ℝ × E => (K : ℝ) * dist d a.2) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := d)).dist
      (tendsto_snd : Tendsto Prod.snd (𝓝[>] (0 : ℝ) ×ˢ 𝓝 d) (𝓝 d))).const_mul (K : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    (.of_forall fun _ => dist_nonneg)
  filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin, h₁.eventually hs,
    (tendsto_displacement x d).eventually hs] with a (ha : 0 < a.1) h₁a h₂a
  simp only [Function.comp_apply, dist_smul₀, dist_sub_right, norm_inv]
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ha.ne')]
  simpa only [dist_add_left, dist_smul₀, mul_left_comm (K : ℝ)] using
    hK.dist_le_mul _ h₁a _ h₂a

structure SemismoothAt (f : E → F) (x : E) : Prop where
  lipschitz : LocallyLipschitzAt f x
  directional : RightDifferentiableAt f x
  remainder : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y,
    ‖f y - f x - V (y - x)‖ ≤ ε * ‖y - x‖

structure SemismoothOrderAt (f : E → F) (x : E) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  lipschitz : LocallyLipschitzAt f x
  directional : RightDifferentiableAt f x
  remainder : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y,
    ‖f y - f x - V (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + ρ)

abbrev StronglySemismoothAt (f : E → F) (x : E) : Prop := SemismoothOrderAt f x 1

theorem StronglySemismoothAt.quadratic (hf : StronglySemismoothAt f x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y,
      ‖f y - f x - V (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  simpa only [one_add_one_eq_two, Real.rpow_two] using hf.remainder

alias SemismoothOrderAt.quadratic := StronglySemismoothAt.quadratic

theorem SemismoothOrderAt.mono (hf : SemismoothOrderAt f x ρ) {σ : ℝ}
    (hσ : 0 < σ) (hle : σ ≤ ρ) : SemismoothOrderAt f x σ := by
  obtain ⟨C, hC, h⟩ := hf.remainder
  refine ⟨hσ, hf.lipschitz, hf.directional, C, hC, ?_⟩
  filter_upwards [h, Metric.ball_mem_nhds x zero_lt_one] with y hy hy' V hV
  by_cases he : y = x
  · subst y
    simp [Real.zero_rpow (by positivity : (1 + σ) ≠ 0)]
  rw [Metric.mem_ball, dist_eq_norm] at hy'
  exact (hy V hV).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge
    (norm_pos_iff.mpr (sub_ne_zero.mpr he)) hy'.le (add_le_add_right hle _)) hC.le)

theorem SemismoothOrderAt.semismoothAt (hf : SemismoothOrderAt f x ρ) : SemismoothAt f x := by
  refine ⟨hf.lipschitz, hf.directional, fun ε hε => ?_⟩
  obtain ⟨C, _, hC⟩ := hf.remainder
  have ht : Tendsto (fun y => C * ‖y - x‖ ^ ρ) (𝓝 x) (𝓝 0) := by
    simpa only [id_eq, sub_self, norm_zero, Real.zero_rpow hf.pos.ne', mul_zero] using
      (((tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).norm.rpow_const
        (.inr hf.pos.le)).const_mul C
  filter_upwards [hC, ht.eventually_lt_const hε] with y hy hεy V hV
  refine (hy V hV).trans ?_
  rw [Real.rpow_add_of_nonneg (norm_nonneg _) zero_le_one hf.pos.le, Real.rpow_one,
    mul_comm ‖y - x‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hεy.le (norm_nonneg _)

theorem clarkeJacobian_remainder_of_fderiv (hl : LocallyLipschitzAt f x) {r : E → ℝ}
    (hr : Continuous r) (h : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y →
      ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ r y) :
    ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f y, ‖f y - f x - V (y - x)‖ ≤ r y := by
  filter_upwards [hl.eventually, eventually_eventually_nhds.mpr h] with y hy hnear
  let A := (ContinuousLinearMap.apply ℝ F (y - x)).toLinearMap
  have hb : bJacobian f y ⊆ A ⁻¹' Metric.closedBall (f y - f x) (r y) := by
    intro V hV
    obtain ⟨u, hu, hlim, hder⟩ := mem_bJacobian_iff.mp hV
    change V (y - x) ∈ Metric.closedBall (f y - f x) (r y)
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
    have hev : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
      continuous_fst.clm_apply continuous_snd
    have hA : Tendsto (fun n => fderiv ℝ f (u n) (u n - x)) atTop (𝓝 (V (y - x))) :=
      (hev.tendsto (V, y - x)).comp (hder.prodMk_nhds (hlim.sub tendsto_const_nhds))
    apply le_of_tendsto_of_tendsto
      ((((hy.continuousAt.tendsto.comp hlim).sub tendsto_const_nhds).sub hA).norm)
      ((hr.tendsto y).comp hlim)
    filter_upwards [hlim.eventually hnear] with n hn using hn (hu n)
  intro V hV
  have hv : V (y - x) ∈ Metric.closedBall (f y - f x) (r y) :=
    convexHull_min hb ((convex_closedBall _ _).linear_preimage A) hV
  rwa [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hv

theorem SemismoothAt.of_fderiv (hl : LocallyLipschitzAt f x) (hd : RightDifferentiableAt f x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y →
      ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ ε * ‖y - x‖) : SemismoothAt f x :=
  ⟨hl, hd, fun ε hε => clarkeJacobian_remainder_of_fderiv hl
    (continuous_const.mul (continuous_id.sub continuous_const).norm) (h ε hε)⟩

theorem SemismoothOrderAt.of_fderiv (hp : 0 < ρ) (hl : LocallyLipschitzAt f x)
    (hd : RightDifferentiableAt f x) (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y →
      ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ C * ‖y - x‖ ^ (1 + ρ)) : SemismoothOrderAt f x ρ := by
  obtain ⟨C, hC, hb⟩ := h
  exact ⟨hp, hl, hd, C, hC, clarkeJacobian_remainder_of_fderiv hl
    (continuous_const.mul ((continuous_id.sub continuous_const).norm.rpow_const
      fun _ => .inr (add_nonneg zero_le_one hp.le))) hb⟩

theorem StronglySemismoothAt.of_fderiv (hl : LocallyLipschitzAt f x) (hd : RightDifferentiableAt f x)
    (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y →
      ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ C * ‖y - x‖ ^ 2) : StronglySemismoothAt f x := by
  apply SemismoothOrderAt.of_fderiv zero_lt_one hl hd
  simpa only [one_add_one_eq_two, Real.rpow_two] using h

private theorem dist_slope_action {t : ℝ} (ht : 0 < t) (V : E →L[ℝ] F) :
    dist (t⁻¹ • (f (x + t • d) - f x)) (V d) =
      ‖t‖⁻¹ * ‖f (x + t • d) - f x - V (x + t • d - x)‖ := by
  rw [dist_eq_norm, add_sub_cancel_left, map_smul, ← norm_inv, ← norm_smul,
    smul_sub _ (_ - _) (t • V d), inv_smul_smul₀ ht.ne']

theorem SemismoothAt.hadamard (hf : SemismoothAt f x) (hd : HasRightDerivative f x d v)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ a : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 d, ∀ V ∈ clarkeJacobian f (x + a.1 • a.2),
      dist (V a.2) v < ε := by
  let η := ε / 2 / (‖d‖ + 1)
  have hη : 0 < η := div_pos (half_pos hε) (by positivity)
  have hn : ∀ᶠ a : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 d, ‖a.2‖ < ‖d‖ + 1 :=
    tendsto_snd.norm.eventually_lt_const (lt_add_one _)
  filter_upwards [tendsto_fst.eventually eventually_mem_nhdsWithin, hn,
    (tendsto_displacement x d).eventually (hf.remainder η hη),
    Metric.tendsto_nhds.mp (hd.hadamard hf.lipschitz) _ (half_pos hε)] with
    a (ha : 0 < a.1) ha' hb hs V hV
  apply lt_of_le_of_lt (dist_triangle _ (a.1⁻¹ • (f (x + a.1 • a.2) - f x)) _)
  rw [dist_comm (V _), dist_slope_action ha, ← add_halves ε]
  refine add_lt_add_of_le_of_lt ?_ hs
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr ha.ne')]
  refine (hb V hV).trans ?_
  rw [add_sub_cancel_left, norm_smul, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc
    η * ‖a.2‖ ≤ η * (‖d‖ + 1) := mul_le_mul_of_nonneg_left ha'.le hη.le
    _ = ε / 2 := div_mul_cancel₀ _ (by positivity)

theorem semismoothAt_iff_hadamard [FiniteDimensional ℝ E] :
    SemismoothAt f x ↔ LocallyLipschitzAt f x ∧ ∀ d, ∃ v, HasRightDerivative f x d v ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℝ × E in 𝓝[>] 0 ×ˢ 𝓝 d,
        ∀ V ∈ clarkeJacobian f (x + a.1 • a.2), dist (V a.2) v < ε := by
  constructor
  · intro hf
    refine ⟨hf.lipschitz, fun d => ?_⟩
    obtain ⟨v, hd⟩ := hf.directional d
    exact ⟨v, hd, hf.hadamard hd⟩
  rintro ⟨hl, h⟩
  refine ⟨hl, fun d => (h d).imp fun _ hv => hv.1, fun ε hε => ?_⟩
  let P := fun a : ℝ × E => ∀ V ∈ clarkeJacobian f (x + a.1 • a.2),
    dist (a.1⁻¹ • (f (x + a.1 • a.2) - f x)) (V a.2) ≤ ε
  let _ := FiniteDimensional.proper ℝ E
  have hnear : ∀ᶠ a in 𝓝[>] 0 ×ˢ 𝓝ˢ (Metric.sphere (0 : E) 1), P a := by
    apply (isCompact_sphere _ _).mem_prod_nhdsSet_of_forall
    intro d _
    obtain ⟨v, hd, hv⟩ := h d
    filter_upwards [Metric.tendsto_nhds.mp (hd.hadamard hl) _ (half_pos hε),
      hv _ (half_pos hε)] with a ha ha' V hV
    exact (dist_triangle _ v _).trans ((add_le_add ha.le
      ((dist_comm v (V a.2)).trans_le (ha' V hV).le)).trans_eq (add_halves ε))
  have hu := eventually_prod_principal_iff.mp
    (hnear.filter_mono (prod_mono le_rfl principal_le_nhdsSet))
  have hn : Tendsto (fun y => ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using ((tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).norm
  filter_upwards [hn.eventually (eventually_nhdsWithin_iff.mp hu)] with y hy V hV
  by_cases he : y - x = 0
  · simp [sub_eq_zero.mp he]
  have ht := norm_pos_iff.mpr he
  let u := NormedSpace.normalize (y - x)
  have hu' : u ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact NormedSpace.norm_normalize_eq_one_iff.mpr he
  have hp : x + ‖y - x‖ • u = y := by simp [u, NormedSpace.norm_smul_normalize]
  have hb := hy ht u hu' V (by simpa only [hp] using hV)
  rw [dist_slope_action ht, hp, Real.norm_of_nonneg ht.le, inv_mul_le_iff₀ ht, mul_comm] at hb
  exact hb

end Optimlib
