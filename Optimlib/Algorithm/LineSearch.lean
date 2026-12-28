/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Optimlib.Analysis.Descent
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Armijo backtracking in a real Hilbert space

Differentiability at the current point suffices for finite termination along a descent
direction. For convergence of the gradient norms we also use a Lipschitz gradient,
a lower bound on the objective and uniform angle and length bounds on the directions.
Near a stationary point with a continuous, coercive Hessian, a Newton direction passes
the test at the full step when `0 < c < 1 / 2`.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Armijo sufficient decrease with coefficient `c` and trial step `t` along `d`. -/
def Armijo (f : H → ℝ) (x d : H) (c t : ℝ) : Prop :=
  f (x + t • d) ≤ f x + c * t * ⟪gradient f x, d⟫

/-- The first accepted trial has index `n`, starting at `t₀` and shrinking by `β`. -/
def IsArmijoBacktracking (f : H → ℝ) (x d : H) (c t₀ β : ℝ) (n : ℕ) : Prop :=
  IsLeast {k : ℕ | Armijo f x d c (t₀ * β ^ k)} n

variable {f : H → ℝ} {x d : H} {c t t₀ β a μ : ℝ}

/-- No reduction is needed exactly when the initial trial passes the test. -/
@[simp] theorem isArmijoBacktracking_zero_iff :
    IsArmijoBacktracking f x d c t₀ β 0 ↔ Armijo f x d c t₀ := by
  constructor
  · intro h
    simpa using (show Armijo f x d c (t₀ * β ^ 0) from h.1)
  · intro h
    exact ⟨by simpa using h, fun k _ => Nat.zero_le k⟩

/-- Every sufficiently small positive step along a descent direction passes the test. -/
theorem eventually_armijo (hd : DifferentiableAt ℝ f x) (hdir : ⟪gradient f x, d⟫ < 0)
    (hc : c < 1) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Armijo f x d c t := by
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have hf := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  rw [← inner_gradient_left] at hf
  have hlt : ⟪gradient f x, d⟫ < c * ⟪gradient f x, d⟫ := by
    simpa using mul_lt_mul_of_neg_right hc hdir
  filter_upwards [(hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually
    (gt_mem_nhds hlt), self_mem_nhdsWithin] with t ht ht0
  change 0 < t at ht0
  simp only [slope_def_field, Function.comp_apply, zero_smul, add_zero, sub_zero] at ht
  unfold Armijo
  linarith only [(div_lt_iff₀ ht0).mp ht]

/-- Geometric backtracking terminates at a unique first accepted index. -/
theorem existsUnique_armijoBacktracking (hd : DifferentiableAt ℝ f x)
    (hdir : ⟪gradient f x, d⟫ < 0) (hc : c < 1) (ht₀ : 0 < t₀) (hβ : 0 < β)
    (hβ' : β < 1) : ∃! n, IsArmijoBacktracking f x d c t₀ β n := by
  classical
  have ht : Tendsto (fun k : ℕ => t₀ * β ^ k) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => mul_pos ht₀ (pow_pos hβ k)⟩
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ').const_mul t₀
  have hex := (ht.eventually (eventually_armijo hd hdir hc)).exists
  have hfirst : IsArmijoBacktracking f x d c t₀ β (Nat.find hex) :=
    ⟨Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
  exact ⟨_, hfirst, fun _ h => IsLeast.unique h hfirst⟩

variable {L : ℝ≥0}

/-- Rejection forces the trial displacement to be large relative to the gradient.
The extra `1` in the denominator allows `L = 0`. -/
private theorem le_step_norm_of_not_armijo (hd : Differentiable ℝ f)
    (hL : LipschitzWith L (gradient f)) (hc : c < 1) (ht : 0 < t)
    (hang : a * ‖gradient f x‖ * ‖d‖ ≤ -⟪gradient f x, d⟫) (hr : ¬Armijo f x d c t) :
    2 * (1 - c) * a / (L + 1 : ℝ) * ‖gradient f x‖ ≤ t * ‖d‖ := by
  have hb := descent_lemma (x := x) (y := x + t • d) (fun z _ => hd z) hL.lipschitzOnWith
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le] at hb
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr fun h => hr (by simp [Armijo, h])
  have h := (lt_of_not_ge hr).trans_le hb
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity), ← mul_le_mul_iff_of_pos_right
    (mul_pos ht hdn)]
  linarith only [h, mul_le_mul_of_nonneg_left hang (mul_nonneg (sub_nonneg.mpr hc.le) ht.le),
    sq_nonneg (t * ‖d‖)]

/-- A uniform lower bound on displacement, including trials accepted without shrinking. -/
theorem IsArmijoBacktracking.le_step_norm {n : ℕ} (h : IsArmijoBacktracking f x d c t₀ β n)
    (hd : Differentiable ℝ f) (hL : LipschitzWith L (gradient f)) (hc : c < 1)
    (ht₀ : 0 < t₀) (hβ : 0 < β) (hang : a * ‖gradient f x‖ * ‖d‖ ≤ -⟪gradient f x, d⟫)
    (hlen : μ * ‖gradient f x‖ ≤ ‖d‖) :
    min (t₀ * μ) (β * (2 * (1 - c) * a / (L + 1 : ℝ))) * ‖gradient f x‖ ≤
      t₀ * β ^ n * ‖d‖ := by
  cases n with
  | zero =>
    rw [pow_zero, mul_one]
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hlen ht₀.le
  | succ n =>
    have hr : ¬Armijo f x d c (t₀ * β ^ n) := fun ha => (Nat.not_succ_le_self n) (h.2 ha)
    have hb := le_step_norm_of_not_armijo hd hL hc (mul_pos ht₀ (pow_pos hβ n)) hang hr
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans ?_
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hb hβ.le]

/-- With directions making a uniformly acute angle with the negative gradient and
length at least `μ` times the gradient norm, the gradient norms tend to zero.
No upper bound on the lengths, convexity or convergence of the iterates is required. -/
theorem armijoBacktracking_tendsto_norm_gradient {x d : ℕ → H} {n : ℕ → ℕ} {b : ℝ}
    (hd : Differentiable ℝ f) (hL : LipschitzWith L (gradient f)) (hb : ∀ y, b ≤ f y)
    (hc : 0 < c) (hc' : c < 1) (ht₀ : 0 < t₀) (hβ : 0 < β)
    (ha : 0 < a) (hμ : 0 < μ)
    (hang : ∀ i, a * ‖gradient f (x i)‖ * ‖d i‖ ≤ -⟪gradient f (x i), d i⟫)
    (hlen : ∀ i, μ * ‖gradient f (x i)‖ ≤ ‖d i‖)
    (hsearch : ∀ i, IsArmijoBacktracking f (x i) (d i) c t₀ β (n i))
    (hstep : ∀ i, x (i + 1) = x i + (t₀ * β ^ n i) • d i) :
    Tendsto (fun i => ‖gradient f (x i)‖) atTop (𝓝 0) := by
  let δ := min (t₀ * μ) (β * (2 * (1 - c) * a / (L + 1 : ℝ)))
  have hδ : 0 < δ := by
    have := sub_pos.mpr hc'
    unfold δ
    positivity
  have h := tendsto_zero_of_telescope (v := fun i => f (x i) / (c * a * δ))
    (b := b / (c * a * δ)) (e := fun i => ‖gradient f (x i)‖ ^ 2)
    (fun i => div_le_div_of_nonneg_right (hb _) (by positivity)) (fun _ => sq_nonneg _) <| by
      intro i
      have hlen' := (hsearch i).le_step_norm hd hL hc' ht₀ hβ (hang i) (hlen i)
      have hdec : Armijo f (x i) (d i) c (t₀ * β ^ n i) := (hsearch i).1
      rw [← sub_div, le_div_iff₀ (by positivity), hstep]
      unfold Armijo at hdec
      dsimp [δ]
      linarith only [hdec, mul_le_mul_of_nonneg_left (hang i)
        (show 0 ≤ c * (t₀ * β ^ n i) by positivity), mul_le_mul_of_nonneg_left hlen'
        (show 0 ≤ c * a * ‖gradient f (x i)‖ by positivity)]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h.sqrt

/-! ## Full steps for Newton directions -/

private theorem antitoneOn_unitInterval {g g' : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0) : AntitoneOn g (Icc 0 1) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => h t (interior_subset ht))

variable {A : H → H →L[ℝ] H}

/-- A bound on the directional Hessian along the trial segment suffices for acceptance
of the full step. No sign assumption on the Hessian away from `d` is needed. -/
theorem armijo_one_of_hessian_le
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℝ f (x + t • d))
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (gradient f) (A (x + t • d)) (x + t • d))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ⟪A (x + t • d) d, d⟫ ≤
      -2 * (1 - c) * ⟪gradient f x, d⟫) : Armijo f x d c 1 := by
  let s := ⟪gradient f x, d⟫
  let B := -2 * (1 - c) * s
  let g (t : ℝ) := f (x + t • d) - s * t - B / 2 * t ^ 2
  let g' (t : ℝ) := ⟪gradient f (x + t • d), d⟫ - s - B * t
  have hl (t : ℝ) : HasDerivAt (fun r : ℝ => x + r • d) d t := by
    simpa using (((hasDerivAt_id' t).smul_const d).const_add x)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hf := (hd t ht).hasFDerivAt.comp_hasDerivAt t (hl t)
    refine ((hf.fun_sub ((hasDerivAt_id' t).const_mul s)).fun_sub
      (((hasDerivAt_id' t).fun_pow 2).const_mul (B / 2))).congr_deriv ?_
    dsimp [g']
    rw [inner_gradient_left]
    ring
  have hg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt g' (⟪A (x + t • d) d, d⟫ - B) t := by
    have he := ((hA t ht).comp_hasDerivAt t (hl t)).inner ℝ (hasDerivAt_const t d)
    refine ((he.fun_sub (hasDerivAt_const t s)).fun_sub
      ((hasDerivAt_id' t).const_mul B)).congr_deriv ?_
    simp
  have hanti := antitoneOn_unitInterval hg' fun t ht => sub_nonpos.mpr (hb t ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hanti' := antitoneOn_unitInterval hg fun t ht =>
    (hanti h0 ht ht.1).trans (by simp [g', s])
  have h := hanti' h0 (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  simp only [g, B, s, one_smul, zero_smul, add_zero, mul_zero, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h
  unfold Armijo
  rw [one_smul]
  linarith only [h]

omit [CompleteSpace H] in
private theorem inner_sub_le_dist_mul_sq (S T : H →L[ℝ] H) (d : H) :
    ⟪S d, d⟫ - ⟪T d, d⟫ ≤ dist S T * ‖d‖ ^ 2 := by
  rw [← inner_sub_left, dist_eq_norm, sq, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((S - T).le_opNorm d) (norm_nonneg _))

/-- Near a stationary point `p` with a continuous, coercive Hessian, every solution of
the Newton direction equation passes the Armijo test at step `1`. In particular, if
the iterates tend to `p`, backtracking from `1` eventually needs no reductions.
Existence of a Newton direction is separate from this acceptance test. -/
theorem eventually_armijo_newton {p : H} {m : ℝ}
    (hd : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x)
    (hA : ∀ᶠ x in 𝓝 p, HasFDerivAt (gradient f) (A x) x) (hcont : ContinuousAt A p)
    (hstat : gradient f p = 0) (hm : 0 < m) (hpos : ∀ d, m * ‖d‖ ^ 2 ≤ ⟪A p d, d⟫)
    (hc : 0 < c) (hc' : c < 1 / 2) :
    ∀ᶠ x in 𝓝 p, ∀ d, A x d = -gradient f x → Armijo f x d c 1 := by
  let ε := (1 - 2 * c) * m / 4
  have hε : 0 < ε := by
    have : 0 < 1 - 2 * c := by linarith
    unfold ε
    positivity
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp
    (hd.and (hA.and (Metric.tendsto_nhds.mp hcont.tendsto ε hε)))
  have hg := hA.self_of_nhds.continuousAt.tendsto
  rw [hstat] at hg
  filter_upwards [Metric.ball_mem_nhds p (half_pos hr),
    Metric.tendsto_nhds.mp hg (m / 2 * (r / 2)) (by positivity)] with x hx hxg d heq
  have hx' : x ∈ Metric.ball p r := (Metric.ball_subset_ball (half_le_self hr.le)) hx
  have hxp : dist (A x) (A p) < ε := (hs hx').2.2
  -- Coercivity persists at `x` and controls the length of the Newton step.
  have hco : m / 2 * ‖d‖ ^ 2 ≤ ⟪A x d, d⟫ := by
    have hsmall : dist (A p) (A x) ≤ m / 2 := by
      rw [dist_comm]
      unfold ε at hxp
      linarith only [hxp, hm, mul_pos hc hm]
    linarith only [hpos d, inner_sub_le_dist_mul_sq (A p) (A x) d,
      mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖d‖)]
  have hlen : ‖d‖ < r / 2 := by
    by_cases h : d = 0
    · simpa [h] using half_pos hr
    rw [dist_zero_right] at hxg
    have hu := real_inner_le_norm (A x d) d
    rw [heq, norm_neg] at hu
    rw [heq] at hco
    have hdpos := norm_pos_iff.mpr h
    apply (mul_lt_mul_iff_of_pos_left (mul_pos (half_pos hm) hdpos)).mp
    linarith only [hco, hu, mul_lt_mul_of_pos_right hxg hdpos]
  have hend : x + d ∈ Metric.ball p r := by
    have ht := dist_triangle (x + d) x p
    rw [dist_self_add_left] at ht
    exact ht.trans_lt ((add_lt_add hlen hx).trans_eq (add_halves r))
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    hs ((convex_ball p r).add_smul_mem hx' hend ht)
  refine armijo_one_of_hessian_le (A := A) (fun t ht => (hseg t ht).1)
    (fun t ht => (hseg t ht).2.1) ?_
  intro t ht
  have hdist : dist (A (x + t • d)) (A x) ≤ ε + ε :=
    (dist_triangle_right _ _ (A p)).trans (add_le_add (hseg t ht).2.2.le hxp.le)
  have hdiff := (inner_sub_le_dist_mul_sq (A (x + t • d)) (A x) d).trans
    (mul_le_mul_of_nonneg_right hdist (sq_nonneg ‖d‖))
  rw [heq, inner_neg_left] at hco hdiff
  unfold ε at hdiff
  linarith only [hdiff, mul_le_mul_of_nonneg_left hco (by linarith : 0 ≤ 1 - 2 * c)]

end Optimlib
