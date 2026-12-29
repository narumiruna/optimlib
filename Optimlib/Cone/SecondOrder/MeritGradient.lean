/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Optimlib.Cone.SecondOrder.MeritDerivative

public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- Only the two products in the gradient need to be unique at a singular root.
A convergent subsequence of the bounded auxiliary vectors recovers both products. -/
private theorem continuous_socFBGrad :
    Continuous (fun p : V × V => (socFBGradX p.1 p.2, socFBGradY p.1 p.2)) := by
  have hj : Continuous (fun p : V × V => socJordanProduct p.1 p.2) := by
    unfold socJordanProduct
    fun_prop
  refine continuous_iff_continuousAt.mpr fun p => tendsto_of_subseq_tendsto ?_
  intro u hu
  let a := fun n => socFBAux (u n).1 (u n).2
  have ha (n : ℕ) : a n ∈ Metric.closedBall (0 : V) 3 :=
    mem_closedBall_zero_iff.mpr (socFBAux_spec _ _).2
  obtain ⟨h, _, σ, hσ, hh⟩ := (isCompact_closedBall _ _).tendsto_subseq ha
  have hp := hu.comp hσ.tendsto_atTop
  have hz := (continuous_socFBRoot.tendsto p).comp hp
  have hφ := hz.sub (hp.fst_nhds.add hp.snd_nhds)
  -- The subsequential limit still solves the auxiliary equation at p.
  have he : socJordanProduct (socFBRoot p.1 p.2) h = socFischerBurmeister p.1 p.2 :=
    tendsto_nhds_unique_of_eventuallyEq ((hj.tendsto _).comp (hz.prodMk_nhds hh)) hφ
      (Eventually.of_forall fun n => (socFBAux_spec (u (σ n)).1 (u (σ n)).2).1)
  obtain ⟨hx, hy⟩ := socFBRoot_mul_unique he (socFBAux_spec _ _).1
  refine ⟨σ, ?_⟩
  dsimp only [socFBGradX, socFBGradY]
  rw [← hx, ← hy]
  exact (((hj.tendsto _).comp (hp.fst_nhds.prodMk_nhds hh)).sub hφ).prodMk_nhds
    (((hj.tendsto _).comp (hp.snd_nhds.prodMk_nhds hh)).sub hφ)

theorem continuous_socFBGradX :
    Continuous (fun p : V × V => socFBGradX p.1 p.2) :=
  continuous_socFBGrad.fst

theorem continuous_socFBGradY :
    Continuous (fun p : V × V => socFBGradY p.1 p.2) :=
  continuous_socFBGrad.snd

/-- The Fischer–Burmeister merit is continuously differentiable everywhere,
including the singular boundary and the origin (Chen and Tseng, Proposition 2). -/
theorem contDiff_socFBMerit :
    ContDiff ℝ 1 (fun p : V × V => socFBMerit p.1 p.2) := by
  refine contDiff_one_iff_hasFDerivAt.mpr ⟨_, ?_, fun p => hasFDerivAt_socFBMerit p.1 p.2⟩
  exact ((innerSL ℝ).continuous.comp continuous_socFBGradX).continuousLinearMapCoprod
    ((innerSL ℝ).continuous.comp continuous_socFBGradY)

end Optimlib
