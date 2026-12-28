/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Projection
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Right directional derivative of the second-order cone projection

Away from the scalar axis, differentiate the two weighted frame elements. At a
zero spectral value the scalar positive part requires a one-sided derivative.
At the vertex, positive homogeneity gives the derivative without differentiating
the norm at zero.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- Right directional derivative of the second-order cone projection. The first two
branches are the open cone and its negative. The remaining branches are the vertex,
the two nonzero boundaries and the region between the cones, respectively. -/
def socProjectionDirectionalDeriv (x d : V) : V :=
  let r := ‖x.snd‖
  let w := NormedSpace.normalize x.snd
  let β := ⟪w, d.snd⟫
  if r < x.fst then d
  else if x.fst < -r then 0
  else if r = 0 then socPosPart d
  else if x.fst = r then d + max (β - d.fst) 0 • socFrameMin w
  else if x.fst = -r then max (d.fst + β) 0 • socFrameMax w
  else (d.fst + β) • socFrameMax w +
    WithLp.toLp 2 (0, ((x.fst + r) / (2 * r)) • (d.snd - β • w))

/-- The right derivative of the scalar positive part, including a tangential
approach to zero. -/
private theorem hasDerivWithinAt_max_zero {g : ℝ → ℝ} {b : ℝ}
    (hg : HasDerivWithinAt g b (Ici 0) 0) :
    HasDerivWithinAt (fun h => max (g h) 0)
      (if 0 < g 0 then b else if g 0 < 0 then 0 else max b 0) (Ici 0) 0 := by
  split_ifs with hp hn
  · apply hg.congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [tendsto_const_nhds.eventually_lt hg.continuousWithinAt hp] with h hh
    exact max_eq_left hh.le
  · apply (hasDerivWithinAt_const _ _ (0 : ℝ)).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [hg.continuousWithinAt.tendsto.eventually_lt tendsto_const_nhds hn] with h hh
    exact max_eq_right hh.le
  · have h0 := le_antisymm (le_of_not_gt hp) (le_of_not_gt hn)
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hg ⊢
    apply (hg.max (tendsto_const_nhds (x := (0 : ℝ)))).congr'
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    simp only [slope_def_field, h0, max_self, sub_zero]
    simpa using max_div_div_right hh.le (g h) 0

private theorem hasDerivWithinAt_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u v : F) : HasDerivWithinAt (fun h : ℝ => u + h • v) v (Ici 0) 0 := by
  simpa using (((hasDerivWithinAt_id (0 : ℝ) (Ici 0)).smul_const v).const_add u)

private theorem hasDerivWithinAt_line_norm {u : E} (hu : ‖u‖ ≠ 0) (v : E) :
    HasDerivWithinAt (fun h : ℝ => ‖u + h • v‖)
      ⟪NormedSpace.normalize u, v⟫ (Ici 0) 0 := by
  have h := (hasDerivWithinAt_line u v).norm_sq.sqrt (by simpa using pow_ne_zero 2 hu)
  simp only [zero_smul, add_zero, Real.sqrt_sq (norm_nonneg _)] at h
  apply h.congr_deriv
  rw [NormedSpace.normalize, real_inner_smul_left]
  field_simp

private theorem hasDerivWithinAt_line_normalize {u : E} (hu : ‖u‖ ≠ 0) (v : E) :
    HasDerivWithinAt (fun h : ℝ => NormedSpace.normalize (u + h • v))
      (‖u‖⁻¹ • (v - ⟪NormedSpace.normalize u, v⟫ • NormedSpace.normalize u)) (Ici 0) 0 := by
  have hr := hasDerivWithinAt_line_norm hu v
  have hne : ∀ᶠ h : ℝ in 𝓝[≥] 0, ‖u + h • v‖ ≠ 0 :=
    hr.continuousWithinAt.tendsto.eventually_ne (by simpa using hu)
  have h := (hr.inv (hne.self_of_nhdsWithin le_rfl)).smul (hasDerivWithinAt_line u v)
  apply h.congr_deriv
  simp only [Pi.inv_apply, zero_smul, add_zero, NormedSpace.normalize, smul_sub, smul_smul]
  rw [neg_div, div_eq_mul_inv, ← inv_pow, neg_smul, sub_eq_add_neg]
  congr 3
  ring

private theorem hasDerivWithinAt_toLp {g : ℝ → E} {b : E}
    (hg : HasDerivWithinAt g b (Ici 0) 0) :
    HasDerivWithinAt (fun h => WithLp.toLp 2 ((1 : ℝ), g h))
      (WithLp.toLp 2 (0, b)) (Ici 0) 0 :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.hasFDerivAt.comp_hasDerivWithinAt _
    ((hasDerivWithinAt_const _ _ (1 : ℝ)).prodMk hg)

private theorem socFrame_boundary (d : V) (w : E) (b : ℝ) :
    max (d.fst - b) 0 • socFrameMin w +
      ((d.fst + b) • socFrameMax w + WithLp.toLp 2 (0, d.snd - b • w)) =
        d + max (b - d.fst) 0 • socFrameMin w := by
  have he : max (d.fst - b) 0 = (d.fst - b) + max (b - d.fst) 0 := by
    rw [← sub_eq_iff_eq_add, ← neg_sub d.fst b, max_zero_sub_max_neg_zero_eq_self]
  rw [he, add_smul, add_right_comm, ← add_assoc, socFrame_linear_combination]
  congr 1
  rw [show (d.fst - b + (d.fst + b)) / 2 = d.fst by ring,
      show (d.fst + b - (d.fst - b)) / 2 = b by ring]
  apply WithLp.ofLp_injective 2
  simp
  rfl

private theorem smul_frame_deriv (t r : ℝ) (v : E) :
    t • (1 / 2 : ℝ) • WithLp.toLp 2 ((0 : ℝ), r⁻¹ • v) =
      WithLp.toLp 2 (0, (t / (2 * r)) • v) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change t * (1 / 2 * 0) = 0
    simp
  · change t • (1 / 2 : ℝ) • r⁻¹ • v = _
    rw [smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv, mul_inv, one_mul, mul_assoc]

private theorem hasDerivWithinAt_socPosPart_between (x d : V)
    (hp : x.fst ≤ ‖x.snd‖) (hn : -‖x.snd‖ ≤ x.fst) (hr : ‖x.snd‖ ≠ 0) :
    HasDerivWithinAt (fun h : ℝ => socPosPart (x + h • d))
      (socProjectionDirectionalDeriv x d) (Ici 0) 0 := by
  have ht := hasDerivWithinAt_line x.fst d.fst
  have hr' := hasDerivWithinAt_line_norm hr d.snd
  have hw := hasDerivWithinAt_line_normalize hr d.snd
  have hmin := (hasDerivWithinAt_max_zero (ht.sub hr')).smul
    ((hasDerivWithinAt_toLp hw.neg).const_smul (1 / 2 : ℝ))
  have hmax := (hasDerivWithinAt_max_zero (ht.add hr')).smul
    ((hasDerivWithinAt_toLp hw).const_smul (1 / 2 : ℝ))
  apply (hmin.add hmax).congr_deriv
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, zero_smul, add_zero,
    sub_pos, not_lt.mpr hp, sub_neg, max_eq_right (sub_nonpos.mpr hp), zero_add,
    max_eq_left (neg_le_iff_add_nonneg.mp hn), socProjectionDirectionalDeriv, not_lt.mpr hn,
    hr, ↓reduceIte]
  rw [smul_frame_deriv, add_comm (WithLp.toLp 2 (0, _))]
  -- On the positive boundary the change of direction contributes all of the
  -- component of the vector direction orthogonal to the frame.
  rcases hp.eq_or_lt with he | hlt
  · have hp' : 0 < x.fst + ‖x.snd‖ := by rw [he]; positivity
    rw [ite_eq_left hp', ite_eq_left he, ite_eq_right (not_lt.mpr he.ge), he, ← two_mul,
      div_self (mul_ne_zero two_ne_zero hr), one_smul]
    exact socFrame_boundary d _ _
  rw [ite_eq_left hlt, zero_smul, zero_add, ite_eq_right hlt.ne]
  -- On the negative boundary the weight of the moving frame is zero.
  rcases hn.eq_or_lt with he | hlt'
  · rw [ite_eq_left he.symm, ← he, neg_add_cancel, zero_div, zero_smul,
      ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    change _ + (0 : V) = _
    rw [add_zero]
    rfl
  · rw [ite_eq_right hlt'.ne', ite_eq_left (neg_lt_iff_pos_add.mp hlt')]
    rfl

/-- The spectral positive part has the stated right directional derivative,
even without a completeness assumption. -/
theorem hasDerivWithinAt_socPosPart (x d : V) :
    HasDerivWithinAt (fun h : ℝ => socPosPart (x + h • d))
      (socProjectionDirectionalDeriv x d) (Ici 0) 0 := by
  have ht := (hasDerivWithinAt_line x.fst d.fst).continuousWithinAt.tendsto
  have hr := (hasDerivWithinAt_line x.snd d.snd).continuousWithinAt.norm.tendsto
  by_cases hp : ‖x.snd‖ < x.fst
  · rw [socProjectionDirectionalDeriv, ite_eq_left hp]
    apply (hasDerivWithinAt_line x d).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [hr.eventually_lt ht (by simpa using hp)] with h hh
    exact socPosPart_of_mem ((mem_secondOrderCone _).mpr hh.le)
  by_cases hn : x.fst < -‖x.snd‖
  · rw [socProjectionDirectionalDeriv, ite_eq_right hp, ite_eq_left hn]
    apply (hasDerivWithinAt_const _ _ (0 : V)).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [hr.eventually_lt ht.neg (by simpa using lt_neg.mpr hn)] with h hh
    apply socPosPart_of_neg_mem
    rw [mem_secondOrderCone]
    change ‖-(x.snd + h • d.snd)‖ ≤ -(x.fst + h • d.fst)
    rw [norm_neg]
    exact hh.le
  by_cases hz : ‖x.snd‖ = 0
  · rw [socProjectionDirectionalDeriv, ite_eq_right hp, ite_eq_right hn, ite_eq_left hz]
    have h0 : x = 0 := by
      apply WithLp.ofLp_injective 2
      exact Prod.ext (show x.fst = 0 by linarith) (norm_eq_zero.mp hz)
    rw [h0]
    apply (hasDerivWithinAt_line 0 (socPosPart d)).congr_of_eventuallyEq_of_mem _ le_rfl
    filter_upwards [self_mem_nhdsWithin] with h hh
    simp only [zero_add, socPosPart_smul_of_nonneg (show 0 ≤ h from hh)]
  exact hasDerivWithinAt_socPosPart_between x d (le_of_not_gt hp) (le_of_not_gt hn) hz

variable [CompleteSpace E]

/-- Along any fixed direction, the metric projection has a right derivative at
step zero, including when the base point is on either boundary or at the vertex. -/
theorem hasDerivWithinAt_socProjection (x d : V) :
    HasDerivWithinAt (fun h : ℝ => coneProjection (secondOrderCone E) (x + h • d))
      (socProjectionDirectionalDeriv x d) (Ici 0) 0 := by
  simp only [coneProjection_secondOrderCone_eq_socPosPart]
  exact hasDerivWithinAt_socPosPart x d

/-- Difference quotient form of the projection derivative as the step decreases to zero. -/
theorem tendsto_socProjection_slope (x d : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (coneProjection (secondOrderCone E) (x + h • d) -
      coneProjection (secondOrderCone E) x)) (𝓝[>] 0) (𝓝 (socProjectionDirectionalDeriv x d)) := by
  have h := hasDerivWithinAt_iff_tendsto_slope.mp (hasDerivWithinAt_socProjection x d)
  rw [Ici_sdiff_left] at h
  simpa only [funext (slope_def_module _ _), sub_zero, zero_smul, add_zero] using h

/-- The slope has the same right limit when the direction varies with the step. -/
theorem tendsto_socProjection_slope_hadamard (x d : V) :
    Tendsto (fun a : ℝ × V => a.1⁻¹ • (coneProjection (secondOrderCone E) (x + a.1 • a.2) -
      coneProjection (secondOrderCone E) x)) (𝓝[>] 0 ×ˢ 𝓝 d) (𝓝 (socProjectionDirectionalDeriv x d)) :=
  tendsto_coneProjection_scaled (secondOrderCone E) (s := id) (u := fun _ => x)
    (v := fun _ => coneProjection (secondOrderCone E) x)
    (eventually_mem_nhdsWithin.mono fun _ ht => (show (0 : ℝ) < _ from ht).ne')
    (tendsto_socProjection_slope x d)

end Optimlib
