/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Biconjugate
public import Optimlib.Problem.NearestPoint

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] {f : H → EReal} {t : ℝ}

/-- The objective for the proximal step of length `t` from `x`. -/
noncomputable def proxObjective (f : H → EReal) (t : ℝ) (x y : H) : EReal :=
  f y + ↑(t⁻¹ * halfSquaredDist x y)

/-- The proximal map selects a minimizer. Its specification requires `0 < t` and
hypotheses ensuring existence and uniqueness. -/
noncomputable def prox (f : H → EReal) (t : ℝ) (x : H) : H :=
  Classical.epsilon fun p => IsMinOn (proxObjective f t x) Set.univ p

private theorem prox_eq_iff_of_existsUnique {x : H}
    (h : ∃! p, IsMinOn (proxObjective f t x) Set.univ p) (p : H) :
    prox f t x = p ↔ IsMinOn (proxObjective f t x) Set.univ p := by
  have hp : IsMinOn (proxObjective f t x) Set.univ (prox f t x) := Classical.epsilon_spec h.exists
  exact ⟨fun e => e ▸ hp, h.unique hp⟩

variable [InnerProductSpace ℝ H]

private theorem halfSquaredDist_segment (x p y : H) (a : ℝ) :
    halfSquaredDist x (p + a • (y - p)) =
      halfSquaredDist x p - a * ⟪x - p, y - p⟫ + a ^ 2 * halfSquaredDist p y := by
  unfold halfSquaredDist
  rw [add_sub_right_comm, norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, ← neg_sub p x, inner_neg_left]
  ring

/-- Compare the minimizer with points approaching it along a segment of the epigraph.
After division by the segment parameter the quadratic error tends to zero. -/
private theorem prox_subgradient_of_isMinOn (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) {x p : H}
    (hp : IsMinOn (proxObjective f t x) Set.univ p) :
    t⁻¹ • (x - p) ∈ convexSubdiff f p := by
  rw [isMinOn_univ_iff] at hp
  have hp' : p ∈ effectiveDomain f := by
    obtain ⟨z, hz⟩ := hf.nonempty
    have h := ne_top_of_le_ne_top (EReal.add_ne_top hz (EReal.coe_ne_top _)) (hp z)
    intro he
    exact h (by rw [proxObjective, he, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)])
  refine ⟨hp', hf.ne_bot p, fun y => ?_⟩
  rw [← hf.coe_toReal hp', ← EReal.coe_add, ← EReal.le_of_forall_lt_iff_le]
  intro r hr
  rw [EReal.coe_le_coe_iff, real_inner_smul_left]
  have hlim : Tendsto (fun a : ℝ => r + a * (t⁻¹ * halfSquaredDist p y)) (𝓝[>] 0) (𝓝 r) := by
    have h : Continuous (fun a : ℝ => r + a * (t⁻¹ * halfSquaredDist p y)) := by fun_prop
    simpa only [zero_mul, add_zero] using
      (h.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply ge_of_tendsto hlim
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with a ha
  have he := hc (x := (p, (f p).toReal)) (hf.coe_toReal hp').ge
    (y := (y, r)) hr.le (sub_nonneg.mpr ha.2) ha.1.le (sub_add_cancel 1 a)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_realEpigraph] at he
  rw [show (1 - a) • p + a • y = p + a • (y - p) by
    rw [sub_smul, one_smul, smul_sub]; abel] at he
  have h := (hp _).trans (add_le_add_left he _)
  rw [proxObjective, ← hf.coe_toReal hp', EReal.toReal_coe, ← EReal.coe_add,
    ← EReal.coe_add, EReal.coe_le_coe_iff, halfSquaredDist_segment] at h
  apply le_of_mul_le_mul_left _ ha.1
  linarith only [h]

/-- Proximal optimality is exactly the subgradient condition at the candidate point. -/
theorem isMinOn_proxObjective_iff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (ht : 0 < t) (x p : H) : IsMinOn (proxObjective f t x) Set.univ p ↔
      t⁻¹ • (x - p) ∈ convexSubdiff f p := by
  refine ⟨prox_subgradient_of_isMinOn hf hc, fun hp => isMinOn_univ_iff.mpr fun y => ?_⟩
  have h := halfSquaredDist_segment x p y 1
  rw [one_smul, add_sub_cancel, one_pow, one_mul, one_mul] at h
  refine le_trans ?_ (add_le_add_left (hp.2.2 y) _)
  rw [proxObjective, add_assoc, ← EReal.coe_add, real_inner_smul_left, h]
  apply add_le_add_right
  apply EReal.coe_le_coe
  have hnonneg : 0 ≤ t⁻¹ * halfSquaredDist p y := by unfold halfSquaredDist; positivity
  linarith only [hnonneg]

private theorem norm_sub_sq_le_inner_of_prox_subgradients {x y p q : H} (ht : 0 < t)
    (hp : t⁻¹ • (x - p) ∈ convexSubdiff f p) (hq : t⁻¹ • (y - q) ∈ convexSubdiff f q) :
    ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
  have h := hp.2.2 q
  have h' := hq.2.2 p
  rw [← neg_sub p q, inner_neg_right] at h
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left]
  apply le_of_mul_le_mul_left _ (inv_pos.mpr ht)
  rw [← EReal.coe_toReal hp.1 hp.2.1, ← EReal.coe_toReal hq.1 hq.2.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left, inner_sub_left] at h h'
  linarith only [h, h']

omit [InnerProductSpace ℝ H] in
private theorem lowerSemicontinuous_proxObjective (hl : LowerSemicontinuous f) (t : ℝ) (x : H) :
    LowerSemicontinuous (proxObjective f t x) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph] at hl ⊢
  have he : realEpigraph (proxObjective f t x) =
      (fun p : H × ℝ => (p.1, p.2 - t⁻¹ * halfSquaredDist x p.1)) ⁻¹' realEpigraph f := by
    ext p
    rw [Set.mem_preimage, mem_realEpigraph, mem_realEpigraph, proxObjective]
    simp only [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  rw [he]
  exact hl.preimage (by unfold halfSquaredDist; fun_prop)

variable [FiniteDimensional ℝ H]

/-- Completing the square in an affine minorant plus the quadratic penalty bounds a
finite sublevel set by a ball centered at `x - t • u`. -/
private theorem exists_isMinOn_proxObjective (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    ∃ p, IsMinOn (proxObjective f t x) Set.univ p := by
  obtain ⟨z, hz⟩ := hf.nonempty
  obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real (bot_lt_iff_ne_bot.mpr (hf.ne_bot z))
  obtain ⟨u, b, _, hu⟩ := exists_affine_minorant_of_lt hf hc hl hr
  let c := (f z).toReal + t⁻¹ * halfSquaredDist x z
  let S := {y | proxObjective f t x y ≤ (c : EReal)}
  have hne : S.Nonempty := ⟨z, by
    change proxObjective f t x z ≤ (c : EReal)
    rw [proxObjective, ← hf.coe_toReal hz, ← EReal.coe_add]⟩
  have hl' := lowerSemicontinuous_proxObjective hl t x
  have hcompact : IsCompact S := by
    apply Metric.isCompact_of_isClosed_isBounded
      (lowerSemicontinuous_iff_isClosed_preimage.mp hl' c)
    rw [Metric.isBounded_iff_subset_closedBall (x - t • u)]
    refine ⟨Real.sqrt (2 * t * (c + b - ⟪u, x⟫) + t ^ 2 * ‖u‖ ^ 2), fun y hy => ?_⟩
    have h := (add_le_add_left (hu y) (↑(t⁻¹ * halfSquaredDist x y) : EReal)).trans hy
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, halfSquaredDist] at h
    have h' := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at h'
    rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_eq_add_sub, add_sub_right_comm]
    apply Real.le_sqrt_of_sq_le
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm u (y - x), inner_sub_right,
      norm_smul, Real.norm_of_nonneg ht.le, mul_pow]
    linarith only [h']
  obtain ⟨p, hp, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hcompact
    (hl'.lowerSemicontinuousOn S)
  refine ⟨p, isMinOn_univ_iff.mpr fun y => ?_⟩
  rcases le_total (proxObjective f t x y) (c : EReal) with hy | hy
  · exact hmin hy
  · exact le_trans hp hy

/-- A proper lower semicontinuous convex function in finite dimensions has a unique
proximal point at every positive step length. -/
theorem existsUnique_prox (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    ∃! p, IsMinOn (proxObjective f t x) Set.univ p := by
  obtain ⟨p, hp⟩ := exists_isMinOn_proxObjective hf hc hl ht x
  refine ⟨p, hp, fun q hq => ?_⟩
  have h := norm_sub_sq_le_inner_of_prox_subgradients ht (prox_subgradient_of_isMinOn hf hc hq)
    (prox_subgradient_of_isMinOn hf hc hp)
  rwa [sub_self, inner_zero_left, ← real_inner_self_eq_norm_sq, real_inner_self_nonpos,
    sub_eq_zero] at h

theorem prox_eq_iff_isMinOn (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x p : H) :
    prox f t x = p ↔ IsMinOn (proxObjective f t x) Set.univ p :=
  prox_eq_iff_of_existsUnique (existsUnique_prox hf hc hl ht x) p

theorem prox_eq_iff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x p : H) :
    prox f t x = p ↔ t⁻¹ • (x - p) ∈ convexSubdiff f p :=
  (prox_eq_iff_isMinOn hf hc hl ht x p).trans (isMinOn_proxObjective_iff hf hc ht x p)

theorem prox_mem_convexSubdiff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    t⁻¹ • (x - prox f t x) ∈ convexSubdiff f (prox f t x) :=
  (prox_eq_iff hf hc hl ht x _).mp rfl

/-- The proximal map is firmly nonexpansive. -/
theorem prox_norm_sub_sq_le_inner (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x y : H) :
    ‖prox f t x - prox f t y‖ ^ 2 ≤ ⟪x - y, prox f t x - prox f t y⟫ :=
  norm_sub_sq_le_inner_of_prox_subgradients ht (prox_mem_convexSubdiff hf hc hl ht x)
    (prox_mem_convexSubdiff hf hc hl ht y)

section Indicator

variable {E : Type*} [NormedAddCommGroup E] {S : Set E}

/-- For an indicator, the proximal objective restricts distance minimization to `S`. -/
theorem isMinOn_proxObjective_convexIndicator_iff (hne : S.Nonempty) (ht : 0 < t) (x p : E) :
    IsMinOn (proxObjective (convexIndicator S) t x) Set.univ p ↔
      p ∈ minimizers (halfSquaredDist x) S := by
  rw [isMinOn_univ_iff, mem_minimizers_iff, isMinOn_iff]
  by_cases hp : p ∈ S
  · simp only [proxObjective, convexIndicator_of_mem hp, zero_add, hp, true_and]
    constructor
    · intro h y hy
      simpa only [convexIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff,
        mul_le_mul_iff_right₀ (inv_pos.mpr ht)] using h y
    intro h y
    by_cases hy : y ∈ S
    · rw [convexIndicator_of_mem hy, zero_add, EReal.coe_le_coe_iff,
        mul_le_mul_iff_right₀ (inv_pos.mpr ht)]
      exact h y hy
    · rw [convexIndicator_of_notMem hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  obtain ⟨y, hy⟩ := hne
  refine iff_of_false (fun h => ?_) (fun h => hp h.1)
  specialize h y
  rw [proxObjective, proxObjective, convexIndicator_of_notMem hp,
    EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), convexIndicator_of_mem hy, zero_add] at h
  exact EReal.coe_ne_top _ (top_le_iff.mp h)

/-- In a real Hilbert space the proximal map of a closed convex set's indicator
is its metric projection, independently of the positive step length. -/
theorem prox_convexIndicator_eq_iff [InnerProductSpace ℝ E] [CompleteSpace E]
    (hne : S.Nonempty) (hcl : IsClosed S) (hc : Convex ℝ S) (ht : 0 < t) (x p : E) :
    prox (convexIndicator S) t x = p ↔ p ∈ minimizers (halfSquaredDist x) S := by
  have h : ∃! q, IsMinOn (proxObjective (convexIndicator S) t x) Set.univ q := by
    simp_rw [isMinOn_proxObjective_convexIndicator_iff hne ht]
    exact existsUnique_nearestPoint hne hcl hc x
  exact (prox_eq_iff_of_existsUnique h p).trans (isMinOn_proxObjective_convexIndicator_iff hne ht x p)

end Indicator

/-- Soft thresholding moves `x` towards zero by `t`, stopping at zero. -/
noncomputable def softThreshold (t x : ℝ) : ℝ :=
  if x < -t then x + t else if t < x then x - t else 0

/-- The proximal map of the absolute value is soft thresholding. -/
theorem prox_abs (ht : 0 < t) (x : ℝ) :
    prox (fun y : ℝ => (↑|y| : EReal)) t x = softThreshold t x := by
  have hf : IsProperFunction (fun y : ℝ => (↑|y| : EReal)) :=
    ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph (fun y : ℝ => (↑|y| : EReal))) := by
    simpa only [realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  have hl := (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ)))
  apply (prox_eq_iff hf hc hl.lowerSemicontinuous ht x _).mpr
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun y => ?_⟩
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, real_inner_smul_left, Real.inner_apply]
  unfold softThreshold
  split_ifs with hx hxt
  · rw [abs_of_neg (by linarith : x + t < 0), sub_add_cancel_left, ← mul_assoc,
      mul_neg, inv_mul_cancel₀ ht.ne']
    linarith only [neg_le_abs y]
  · rw [abs_of_pos (sub_pos.mpr hxt), sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ ht.ne']
    linarith only [le_abs_self y]
  · rw [abs_zero, zero_add, sub_zero, sub_zero, inv_mul_le_iff₀ ht]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨le_of_not_gt hx, le_of_not_gt hxt⟩)
        (abs_nonneg y))

end Optimlib
