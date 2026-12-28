/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace Optimlib.Examples

/-- A convex scalar quadratic with identity gradient and minimum at zero. -/
theorem acceleratedGradient_quadratic_data :
    let f := fun z : ℝ => z ^ 2 / 2
    ConvexOn ℝ univ f ∧ (∀ z, HasGradientAt f z z) ∧ LipschitzWith 1 (gradient f) ∧
      0 ∈ minimizers f univ := by
  intro f
  have hc : StrongConvexOn univ 1 f := by
    rw [strongConvexOn_iff_convex]
    simpa [f, Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using
      convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))
  have hg (z : ℝ) : HasGradientAt f z z := by
    apply HasDerivAt.hasGradientAt'
    refine (((hasDerivAt_id' z).fun_pow 2).div_const 2).congr_deriv ?_
    ring
  refine ⟨strongConvexOn_zero.mp (hc.mono zero_le_one), hg,
    LipschitzWith.of_dist_le_mul fun x y => ?_, mem_univ _, isMinOn_iff.mpr fun z _ => ?_⟩
  · rw [(hg x).gradient, (hg y).gradient, NNReal.coe_one, one_mul]
  · simpa [f] using div_nonneg (sq_nonneg z) (by norm_num : (0 : ℝ) ≤ 2)

/-- Zero penalty gives a smooth accelerated step and a bound at every positive index. -/
theorem acceleratedGradient_quadratic_rate {k : ℕ} (hk : 0 < k) :
    let f := fun z : ℝ => z ^ 2 / 2
    let x := acceleratedProximalGradient f (fun _ => 0) (4 / 5) 1
    (∀ i, x (i + 1) = acceleratedExtrapolate x i / 5) ∧
      f (x k) ≤ 2 / (4 / 5 * ((k : ℝ) + 1) ^ 2) := by
  intro f x
  obtain ⟨hc, hg, hl, hp⟩ := acceleratedGradient_quadratic_data
  have ht : (0 : ℝ) < 4 / 5 := by norm_num
  have hs := acceleratedProximalGradient_succ_of_zero f ht 1
  constructor
  · intro i
    unfold x
    rw [hs, (hg _).gradient, smul_eq_mul]
    ring
  · have h := acceleratedGradient_gap_le hc (fun z => (hg z).differentiableAt) hl ht
      (by norm_num) hp hs hk
    simpa [f, x] using h

/-- The potential decreases even for a nonsmooth objective. Starting from `3`,
the first step gives `1`, and `k + 1 ≥ √(36/ε)` suffices for tolerance `ε`. -/
theorem acceleratedProximalGradient_abs_rate {k : ℕ} (hk : 0 < k) :
    let f := fun z : ℝ => z ^ 2 / 2
    let g := fun z : ℝ => (↑|z| : EReal)
    let F := compositeValue f g
    let x := acceleratedProximalGradient f g (1 / 2) 3
    x 0 = 3 ∧ x 1 = 1 ∧
      Antitone (acceleratedPotential F (1 / 2) x 0) ∧
      F (x k) ≤ 36 / ((k : ℝ) + 1) ^ 2 ∧
      (∀ ε : ℝ, 0 < ε → √(36 / ε) ≤ (k : ℝ) + 1 → F (x k) ≤ ε) ∧
      Tendsto (fun i => F (x i)) atTop (𝓝 0) := by
  intro f g F x
  obtain ⟨hc, hd', hl, _⟩ := acceleratedGradient_quadratic_data
  have hd : Differentiable ℝ f := fun z => (hd' z).differentiableAt
  have hg : IsProperFunction g := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hgc : Convex ℝ (realEpigraph g) := by
    simpa only [g, realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  have hgl : LowerSemicontinuous g :=
    (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous
  have hp : 0 ∈ minimizers F (effectiveDomain g) := by
    refine ⟨EReal.coe_ne_top _, isMinOn_iff.mpr fun y _ => ?_⟩
    simp [F, compositeValue, f, g]
    positivity
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have hLt : (↑(1 : ℝ≥0) : ℝ) * (1 / 2) ≤ 1 := by norm_num
  have hs := acceleratedProximalGradient_succ f g (1 / 2) 3
  have hzero : F 0 = 0 := by norm_num [F, compositeValue, f, g]
  refine ⟨rfl, ?_, antitone_nat_of_succ_le
    (acceleratedProximalGradient_potential_le hc hd hl hg hgc hgl ht hLt hp hs), ?_, ?_, ?_⟩
  · change x (0 + 1) = _
    unfold x
    rw [hs, acceleratedExtrapolate_zero, (hd' _).gradient, prox_abs ht]
    norm_num [softThreshold]
  · have h := acceleratedProximalGradient_gap_le hc hd hl hg hgc hgl ht hLt hp hs hk
    rw [← sub_zero (F (x k)), ← hzero]
    refine h.trans_eq ?_
    norm_num
    field_simp
    ring
  · intro ε hε hcount
    rw [← sub_zero (F (x k)), ← hzero]
    apply acceleratedProximalGradient_gap_le_epsilon hc hd hl hg hgc hgl ht hLt hp hs hk hε
    convert hcount using 2
    norm_num [x]
    ring
  · have h : Tendsto (fun i => F (x i) - F 0) atTop (𝓝 0) :=
      acceleratedProximalGradient_tendsto_gap hc hd hl hg hgc hgl ht hLt hp hs
    simpa only [hzero, sub_zero] using h

/-- A finite initial potential does not require a feasible start. The indicator
of the singleton `{0}` forces every positive iterate to be zero. -/
theorem acceleratedProximalGradient_infeasible_start (f : ℝ → ℝ) :
    let g := convexIndicator ({0} : Set ℝ)
    let x := acceleratedProximalGradient f g 1 1
    x 0 ∉ effectiveDomain g ∧ acceleratedPotential (compositeValue f g) 1 x 0 0 = 1 ∧
      ∀ i, x (i + 1) = 0 := by
  intro g x
  refine ⟨by simp [x, g], by simp [acceleratedPotential, x], fun i => ?_⟩
  unfold x
  rw [acceleratedProximalGradient_succ]
  exact (prox_convexIndicator_eq_iff (singleton_nonempty _) isClosed_singleton
    (convex_singleton _) zero_lt_one _ _).mpr (by simp [mem_minimizers_iff, isMinOn_iff])

/-- The admissible step `4/5` reaches the minimizer at index `3` but then leaves it.
Thus the objective itself need not decrease at every accelerated step. -/
theorem acceleratedGradient_quadratic_not_antitone :
    let f := fun z : ℝ => z ^ 2 / 2
    let x := acceleratedProximalGradient f (fun _ => 0) (4 / 5) 1
    x 3 = 0 ∧ x 4 = -2 / 625 ∧ ¬ Antitone (fun i => f (x i)) := by
  intro f x
  have hs {i : ℕ} : x (i + 1) = acceleratedExtrapolate x i / 5 :=
    (acceleratedGradient_quadratic_rate (Nat.succ_pos i)).1 i
  have h1 : x 1 = 1 / 5 := by
    rw [show 1 = 0 + 1 from rfl, hs, acceleratedExtrapolate_zero]
    rfl
  have h2 : x 2 = 1 / 25 := by
    rw [show 2 = 1 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h1]
  have h3 : x 3 = 0 := by
    rw [show 3 = 2 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h2, h1]
  have h4 : x 4 = -2 / 625 := by
    rw [show 4 = 3 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h3, h2]
  refine ⟨h3, h4, fun h => ?_⟩
  have hbad := h (show 3 ≤ 4 by decide)
  norm_num [f, h3, h4] at hbad

end Optimlib.Examples

#print axioms Optimlib.acceleratedExtrapolate
#print axioms Optimlib.acceleratedExtrapolate_zero
#print axioms Optimlib.acceleratedPotential
#print axioms Optimlib.acceleratedProximalGradient
#print axioms Optimlib.acceleratedProximalGradient_zero
#print axioms Optimlib.acceleratedProximalGradient_succ
#print axioms Optimlib.existsUnique_acceleratedProximalGradient
#print axioms Optimlib.acceleratedProximalGradient_mem
#print axioms Optimlib.acceleratedProximalGradient_potential_le
#print axioms Optimlib.acceleratedProximalGradient_gap_le
#print axioms Optimlib.acceleratedProximalGradient_gap_le_epsilon
#print axioms Optimlib.acceleratedProximalGradient_tendsto_gap
#print axioms Optimlib.acceleratedProximalGradient_succ_of_zero
#print axioms Optimlib.acceleratedGradient_gap_le
#print axioms Optimlib.Examples.acceleratedGradient_quadratic_data
#print axioms Optimlib.Examples.acceleratedGradient_quadratic_rate
#print axioms Optimlib.Examples.acceleratedProximalGradient_abs_rate
#print axioms Optimlib.Examples.acceleratedProximalGradient_infeasible_start
#print axioms Optimlib.Examples.acceleratedGradient_quadratic_not_antitone
