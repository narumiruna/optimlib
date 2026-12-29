/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Semismooth
public import Optimlib.Cone.SecondOrder.RegularCoderivative
public import Optimlib.Cone.SecondOrder.SpectralSemismoothGeometry

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter NormedSpace
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

def socProjectionMixedCLM (w : E) (t : ℝ) : V →L[ℝ] V where
  toFun := socProjectionMixedDeriv w t
  map_add' u v := by
    apply ext_inner_right ℝ
    intro d
    rw [inner_add_left, socProjectionMixedDeriv_inner, inner_add_left,
      socProjectionMixedDeriv_inner, socProjectionMixedDeriv_inner]
  map_smul' a u := by
    apply ext_inner_right ℝ
    intro d
    rw [RingHom.id_apply, real_inner_smul_left, socProjectionMixedDeriv_inner,
      real_inner_smul_left, socProjectionMixedDeriv_inner]
  cont := by unfold socProjectionMixedDeriv; fun_prop

theorem socProjectionMixedCLM_apply (w : E) (t : ℝ) (d : V) :
    socProjectionMixedCLM w t d = socProjectionMixedDeriv w t d := rfl

theorem continuous_socProjectionMixedCLM [FiniteDimensional ℝ E] :
    Continuous (fun p : E × ℝ => socProjectionMixedCLM p.1 p.2) := by
  rw [continuous_clm_apply]
  intro d
  simp only [socProjectionMixedCLM_apply, socProjectionMixedDeriv, socFrameMax]
  fun_prop

variable {x : WithLp 2 (ℝ × E)}

theorem socProjectionDirectionalDeriv_not_odd
    (h : x.fst = ‖x.snd‖ ∨ x.fst = -‖x.snd‖) :
    socProjectionDirectionalDeriv x (-socUnit E) ≠ -socProjectionDirectionalDeriv x (socUnit E) := by
  intro he
  have hf := congrArg WithLp.fst he
  by_cases hr : ‖x.snd‖ = 0
  · have hx : x.fst = 0 := by simpa [hr] using h
    have hp : socUnit E ∈ secondOrderCone E := by simp [socUnit]
    have hn : -(-socUnit E) ∈ secondOrderCone E := by simpa using hp
    simp [socProjectionDirectionalDeriv, hx, hr, socPosPart_of_mem hp,
      socPosPart_of_neg_mem hn] at hf
    simp [socUnit] at hf
  have hp : 0 < ‖x.snd‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hr)
  have hn : -‖x.snd‖ < ‖x.snd‖ := neg_lt_self hp
  rcases h with h | h <;>
    norm_num [socProjectionDirectionalDeriv, h, hr, hn.not_gt, hn.ne, socUnit,
      socFrameMin, socFrameMax] at hf

variable [CompleteSpace E]

local notation "P" => coneProjection (secondOrderCone E)

theorem hasFDerivAt_socProjection_interior (hx : ‖x.snd‖ < x.fst) :
    HasFDerivAt P (ContinuousLinearMap.id ℝ V) x := by
  apply (hasFDerivAt_id (𝕜 := ℝ) x).congr_of_eventuallyEq
  have ht := (WithLp.continuous_fst 2 ℝ E).continuousAt (x := x)
  have hr := (WithLp.continuous_snd 2 ℝ E).norm.continuousAt (x := x)
  filter_upwards [hr.eventually_lt ht hx] with y hy
  rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_mem ((mem_secondOrderCone _).mpr hy.le)]
  rfl

theorem hasFDerivAt_socProjection_neg_interior (hx : x.fst < -‖x.snd‖) :
    HasFDerivAt P (0 : V →L[ℝ] V) x := by
  apply (hasFDerivAt_const (𝕜 := ℝ) (0 : V) x).congr_of_eventuallyEq
  have ht := (WithLp.continuous_fst 2 ℝ E).continuousAt (x := x)
  have hr := (WithLp.continuous_snd 2 ℝ E).norm.continuousAt (x := x)
  filter_upwards [ht.eventually_lt hr.neg hx] with y hy
  rw [coneProjection_secondOrderCone_eq_socPosPart]
  exact socPosPart_of_neg_mem (by simpa using le_neg.mpr hy.le)

theorem hasFDerivAt_socProjection_middle (hl : -‖x.snd‖ < x.fst) (hu : x.fst < ‖x.snd‖) :
    HasFDerivAt P (socProjectionMixedCLM (normalize x.snd)
      ((x.fst + ‖x.snd‖) / (2 * ‖x.snd‖))) x := by
  have hn : x.snd ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  obtain ⟨_, hmax, _, hw⟩ := contDiffAt_socSpectralData hn (n := 1)
  have hd : DifferentiableAt ℝ P x := by
    apply ((hmax.smul hw).differentiableAt one_ne_zero).congr_of_eventuallyEq
    have ht := (WithLp.continuous_fst 2 ℝ E).continuousAt (x := x)
    have hr := (WithLp.continuous_snd 2 ℝ E).norm.continuousAt (x := x)
    filter_upwards [hr.neg.eventually_lt ht hl, ht.eventually_lt hr hu] with y h₁ h₂
    change P y = socLambdaMax y • socFrameMax (normalize y.snd)
    rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_middle h₁ h₂,
      socLambdaMax, socFrameMax, smul_smul, mul_one_div]
  have he : fderiv ℝ P x = socProjectionMixedCLM (normalize x.snd)
      ((x.fst + ‖x.snd‖) / (2 * ‖x.snd‖)) := by
    apply ContinuousLinearMap.ext
    intro d
    rw [socProjectionMixedCLM_apply, ← socProjectionDirectionalDeriv_middle hl hu]
    exact tendsto_nhds_unique (hasRightDerivative_fderiv hd d) (tendsto_socProjection_slope x d)
  rw [← he]
  exact hd.hasFDerivAt

theorem differentiableAt_socProjection_iff :
    DifferentiableAt ℝ P x ↔ x.fst ≠ ‖x.snd‖ ∧ x.fst ≠ -‖x.snd‖ := by
  constructor
  · intro hd
    have he (d : V) := tendsto_nhds_unique (tendsto_socProjection_slope x d)
      (hasRightDerivative_fderiv hd d)
    rw [← not_or]
    intro h
    exact socProjectionDirectionalDeriv_not_odd h (by rw [he, he, map_neg])
  · rintro ⟨hp, hn⟩
    rcases hp.lt_or_gt with hu | hu
    · rcases hn.lt_or_gt with hl | hl
      · exact (hasFDerivAt_socProjection_neg_interior hl).differentiableAt
      · exact (hasFDerivAt_socProjection_middle hl hu).differentiableAt
    · exact (hasFDerivAt_socProjection_interior hu).differentiableAt

end Optimlib
