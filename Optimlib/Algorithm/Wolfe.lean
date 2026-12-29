/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.LineSearch
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Wolfe steps and the Zoutendijk bound

A strong Wolfe step exists on a differentiable ray bounded below. Weak curvature
and a Lipschitz gradient give the lower bound on step length used to sum the
squared gradient projections. A uniform angle bound then controls the full gradients.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A positive step satisfying Armijo decrease and weak Wolfe curvature.
Both gradients are taken at differentiability points. -/
structure Wolfe (f : E → ℝ) (x d : E) (c₁ c₂ t : ℝ) : Prop where
  pos : 0 < t
  start : DifferentiableAt ℝ f x
  finish : DifferentiableAt ℝ f (x + t • d)
  armijo : Armijo f x d c₁ t
  curvature : c₂ * ⟪gradient f x, d⟫ ≤ ⟪gradient f (x + t • d), d⟫

/-- The strong Wolfe curvature test also bounds positive slopes at the endpoint. -/
structure StrongWolfe (f : E → ℝ) (x d : E) (c₁ c₂ t : ℝ) : Prop where
  pos : 0 < t
  start : DifferentiableAt ℝ f x
  finish : DifferentiableAt ℝ f (x + t • d)
  armijo : Armijo f x d c₁ t
  curvature : |⟪gradient f (x + t • d), d⟫| ≤ -(c₂ * ⟪gradient f x, d⟫)

variable {f : E → ℝ} {x d : E} {c₁ c₂ t b : ℝ}

/-- A strong Wolfe step is also a weak Wolfe step. -/
theorem StrongWolfe.wolfe (h : StrongWolfe f x d c₁ c₂ t) : Wolfe f x d c₁ c₂ t :=
  ⟨h.pos, h.start, h.finish, h.armijo, by simpa using (abs_le.mp h.curvature).1⟩

/-- On a ray bounded below, differentiability at each point suffices for existence.
The directional derivative need not be continuous. -/
theorem exists_strongWolfe
    (hd : ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ f (x + t • d))
    (hb : ∀ t : ℝ, 0 ≤ t → b ≤ f (x + t • d))
    (hdir : ⟪gradient f x, d⟫ < 0) (hc₁ : 0 < c₁) (hc : c₁ < c₂) (hc₂ : c₂ < 1) :
    ∃ t, StrongWolfe f x d c₁ c₂ t := by
  let m := c₁ * ⟪gradient f x, d⟫
  let F (t : ℝ) := f (x + t • d) - m * t
  have hm : m < 0 := mul_neg_of_pos_of_neg hc₁ hdir
  have hF (t : ℝ) (ht : 0 ≤ t) :
      HasDerivAt F (⟪gradient f (x + t • d), d⟫ - m) t := by
    have hl : HasDerivAt (fun u : ℝ => x + u • d) d t := by
      simpa using (((hasDerivAt_id' t).smul_const d).const_add x)
    have hf := (hd t ht).hasFDerivAt.comp_hasDerivAt t hl
    rw [← inner_gradient_left] at hf
    refine (hf.fun_sub ((hasDerivAt_id' t).const_mul m)).congr_deriv ?_
    rw [mul_one]
  -- The affine tilt forces the right endpoint above the initial value.
  obtain ⟨T, hT⟩ := exists_gt (max 0 ((f x - b) / -m))
  obtain ⟨hT₀, hT'⟩ := max_lt_iff.mp hT
  have hright : f x < F T := by
    unfold F
    linarith only [hb T hT₀.le, (div_lt_iff₀ (neg_pos.mpr hm)).mp hT']
  have hcont : ContinuousOn F (Icc 0 T) :=
    fun u hu => (hF u hu.1).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT₀.le) hcont
  -- Armijo with the larger coefficient c₂ gives strict decrease of F near zero.
  have hx : DifferentiableAt ℝ f x := by simpa using hd 0 le_rfl
  have hI : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 T := Ioo_mem_nhdsGT hT₀
  obtain ⟨u, hu, ha⟩ := (hI.and (eventually_armijo hx hdir hc₂)).exists
  have hlt : F t < f x := by
    refine (hmin (show u ∈ Icc 0 T from ⟨hu.1.le, hu.2.le⟩)).trans_lt ?_
    unfold Armijo at ha
    unfold F m
    linarith only [ha, mul_lt_mul_of_pos_right (mul_lt_mul_of_neg_right hc hdir) hu.1]
  have ht₀ : 0 < t := ht.1.lt_of_ne fun he => by simp [← he, F] at hlt
  have htT : t < T := ht.2.lt_of_ne fun he => (hlt.trans hright).ne (congrArg F he)
  have hs := (hmin.isLocalMin (Icc_mem_nhds ht₀ htT)).hasDerivAt_eq_zero (hF t ht.1)
  refine ⟨t, ht₀, hx, hd t ht.1, ?_, ?_⟩
  · unfold Armijo
    unfold F m at hlt
    linarith only [hlt]
  · rw [sub_eq_zero.mp hs, abs_of_neg hm]
    exact neg_le_neg (mul_lt_mul_of_neg_right hc hdir).le

variable {L : ℝ≥0}

/-- Weak Wolfe curvature puts a lower bound on the step along a descent direction. -/
theorem Wolfe.step_lower_bound (h : Wolfe f x d c₁ c₂ t)
    (hL : LipschitzWith L (gradient f)) (hL₀ : 0 < L) (hdir : ⟪gradient f x, d⟫ < 0) :
    (1 - c₂) * (-⟪gradient f x, d⟫) / (L * ‖d‖ ^ 2) ≤ t := by
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr fun he => by simp [he] at hdir
  have hdist := hL.dist_le_mul (x + t • d) x
  rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h.pos.le]
    at hdist
  have hu := (real_inner_le_norm (gradient f (x + t • d) - gradient f x) d).trans
    (mul_le_mul_of_nonneg_right hdist hd.le)
  rw [inner_sub_left] at hu
  rw [div_le_iff₀ (by positivity)]
  linarith only [hu, h.curvature]

variable {x d : ℕ → E} {t : ℕ → ℝ}

/-- The squared projections of the gradients along weak Wolfe directions have a
uniform prefix bound. Only a lower bound along the given orbit is needed. -/
theorem zoutendijk_sum_le (hL : LipschitzWith L (gradient f)) (hL₀ : 0 < L)
    (hb : ∀ i, b ≤ f (x i)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hdir : ∀ i, ⟪gradient f (x i), d i⟫ < 0)
    (hw : ∀ i, Wolfe f (x i) (d i) c₁ c₂ (t i))
    (hstep : ∀ i, x (i + 1) = x i + t i • d i) (k : ℕ) :
    ∑ i ∈ Finset.range k, ⟪gradient f (x i), d i⟫ ^ 2 / ‖d i‖ ^ 2 ≤
      L * (f (x 0) - b) / (c₁ * (1 - c₂)) := by
  have hc := mul_pos hc₁ (sub_pos.mpr hc₂)
  let v (i : ℕ) := L * f (x i) / (c₁ * (1 - c₂))
  refine (sum_range_le_of_telescope (v := v) fun i _ => ?_).trans ?_
  · have hd : 0 < ‖d i‖ := norm_pos_iff.mpr fun he => by simpa [he] using hdir i
    have ht := (div_le_iff₀ (by positivity)).mp ((hw i).step_lower_bound hL hL₀ (hdir i))
    have ha := (hw i).armijo
    unfold Armijo at ha
    rw [← hstep i] at ha
    unfold v
    rw [← sub_div, div_le_div_iff₀ (by positivity) hc]
    linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hc₁ (neg_pos.mpr (hdir i))).le,
      mul_le_mul_of_nonneg_left ha (show 0 ≤ (L : ℝ) * ‖d i‖ ^ 2 by positivity)]
  · unfold v
    rw [← sub_div, ← mul_sub]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_left (hb k) _)
      L.coe_nonneg) hc.le

/-- Zoutendijk summability for a given sequence of weak Wolfe steps. -/
theorem zoutendijk_summable (hL : LipschitzWith L (gradient f)) (hL₀ : 0 < L)
    (hb : ∀ i, b ≤ f (x i)) (hc₁ : 0 < c₁) (hc₂ : c₂ < 1)
    (hdir : ∀ i, ⟪gradient f (x i), d i⟫ < 0)
    (hw : ∀ i, Wolfe f (x i) (d i) c₁ c₂ (t i))
    (hstep : ∀ i, x (i + 1) = x i + t i • d i) :
    Summable fun i => ⟪gradient f (x i), d i⟫ ^ 2 / ‖d i‖ ^ 2 :=
  summable_of_sum_range_le (fun _ => by positivity)
    (zoutendijk_sum_le hL hL₀ hb hc₁ hc₂ hdir hw hstep)

omit [CompleteSpace E] in
/-- If the cosine with the negative gradient is uniformly positive, summability
of the squared projections implies convergence of the full gradient norms. -/
theorem zoutendijk_tendsto_norm_gradient {g : ℕ → E} {a : ℝ}
    (hsum : Summable fun i => ⟪g i, d i⟫ ^ 2 / ‖d i‖ ^ 2)
    (hdir : ∀ i, ⟪g i, d i⟫ < 0) (ha : 0 < a)
    (hang : ∀ i, a * ‖g i‖ * ‖d i‖ ≤ -⟪g i, d i⟫) :
    Tendsto (fun i => ‖g i‖) atTop (𝓝 0) := by
  have hs : Tendsto (fun i => ‖g i‖ ^ 2) atTop (𝓝 0) := by
    have hlim := hsum.tendsto_atTop_zero.div_const (a ^ 2)
    rw [zero_div] at hlim
    refine squeeze_zero (fun _ => sq_nonneg _) (fun i => ?_) hlim
    have hd : 0 < ‖d i‖ := norm_pos_iff.mpr fun he => by simpa [he] using hdir i
    rw [le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by positivity) (hang i) 2]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Optimlib
