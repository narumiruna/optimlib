/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Set
open scoped NNReal Topology

namespace Optimlib.Examples

/-- The scalar quadratic has both smoothness and strong convexity constant one. -/
theorem gradientDescent_quadratic_data :
    let f := fun z : ℝ => z ^ 2 / 2
    (∀ z, HasGradientAt f z z) ∧ LipschitzWith 1 (gradient f) ∧
      StrongConvexOn univ 1 f ∧ IsMinOn f univ 0 := by
  intro f
  have hg (z : ℝ) : HasGradientAt f z z := by
    apply HasDerivAt.hasGradientAt'
    refine (((hasDerivAt_id' z).fun_pow 2).div_const 2).congr_deriv ?_
    ring
  refine ⟨hg, LipschitzWith.of_dist_le_mul fun x y => ?_, ?_, isMinOn_iff.mpr fun z _ => ?_⟩
  · rw [(hg x).gradient, (hg y).gradient, NNReal.coe_one, one_mul]
  · rw [strongConvexOn_iff_convex]
    simpa [f, Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using
      convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ))
  · simpa [f] using div_nonneg (sq_nonneg z) (by norm_num : (0 : ℝ) ≤ 2)

/-- With the conservative smoothness bound `2`, the ratio is `1 / 2`. -/
theorem gradientDescent_quadratic_rate (k : ℕ) :
    let f := fun z : ℝ => z ^ 2 / 2
    let x := gradientDescent f 2⁻¹ 1
    f (x k) ≤ (1 / 2) ^ k * (1 / 2) ∧ Tendsto x atTop (𝓝 0) ∧
      Tendsto (fun i => f (x i) - f 0) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → Real.log (ε / (1 / 2)) / Real.log (1 / 2) ≤ k → f (x k) ≤ ε := by
  intro f x
  obtain ⟨hg, hL, hc, hp⟩ := gradientDescent_quadratic_data
  have hd : Differentiable ℝ f := fun z => (hg z).differentiableAt
  have hl := hL.weaken (by norm_num : (1 : ℝ≥0) ≤ 2)
  have hs (i : ℕ) : x (i + 1) = x i - (↑(2 : ℝ≥0) : ℝ)⁻¹ • gradient f (x i) :=
    gradientDescent_succ f 2⁻¹ 1 i
  refine ⟨?_, gradientDescent_tendsto_of_strongConvexOn hd hl (by norm_num) hs zero_lt_one hc
    (by norm_num) hp, gradientDescent_tendsto_gap hd hl (by norm_num) hs zero_lt_one hc
    (by norm_num) hp, fun ε hε hk => ?_⟩
  · have h := gradientDescent_gap_le_geometric hd hl (by norm_num) hs zero_lt_one hc
      (by norm_num) 0 k
    norm_num [f, x] at h ⊢
    exact h
  · have h := gradientDescent_gap_le_epsilon hd hl (by norm_num) hs zero_lt_one hc
      (by norm_num) (p := 0) (by norm_num [x, f]) hε (k := k)
    norm_num [f, x] at h ⊢
    exact h hk

/-- The endpoint `m = L` requires no logarithmic step count. -/
theorem gradientDescent_quadratic_zero_ratio (a : ℝ) :
    let f := fun z : ℝ => z ^ 2 / 2
    f (gradientDescent f 1 a 1) = 0 := by
  intro f
  obtain ⟨hg, hL, hc, hp⟩ := gradientDescent_quadratic_data
  have hd : Differentiable ℝ f := fun z => (hg z).differentiableAt
  let x := gradientDescent f 1 a
  have hs (i : ℕ) : x (i + 1) = x i - (↑(1 : ℝ≥0) : ℝ)⁻¹ • gradient f (x i) := by
    rw [NNReal.coe_one, inv_one]
    exact gradientDescent_succ f 1 a i
  have h := gradientDescent_gap_le_geometric hd hL zero_lt_one hs zero_lt_one hc
    (by norm_num) 0 1
  have hl : f 0 ≤ f (x 1) := isMinOn_iff.mp hp _ (mem_univ _)
  rw [show f 0 = 0 by norm_num [f]] at hl h
  exact le_antisymm (by simpa using h) hl

/-- At the critical step `2 / L` for `L = 1`, the iterates alternate forever.
The gradients do not tend to zero. -/
theorem gradientDescent_quadratic_critical_step :
    let f := fun z : ℝ => z ^ 2 / 2
    let x := gradientDescent f (2 / 1) 1
    (∀ i, x i = (-1) ^ i) ∧ ¬ Tendsto (fun i => gradient f (x i)) atTop (𝓝 0) := by
  intro f x
  obtain ⟨hg, _⟩ := gradientDescent_quadratic_data
  have hx (i : ℕ) : x i = (-1) ^ i := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      unfold x at *
      rw [gradientDescent_succ, (hg _).gradient, ih, pow_succ, smul_eq_mul]
      ring
  refine ⟨hx, fun h => one_ne_zero (tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds h.abs (.of_forall fun i => ?_))⟩
  change 1 = |gradient f (x i)|
  rw [(hg _).gradient, hx, abs_neg_one_pow]

/-- A smooth double well with minimum value `3` at `±1` and a stationary point at `0`. -/
theorem gradientDescent_double_well_data :
    let f := fun z : ℝ => z ^ 2 + 4 / (1 + z ^ 2)
    (∀ z, HasGradientAt f (2 * z - 8 * z / (1 + z ^ 2) ^ 2) z) ∧
      LipschitzWith 10 (gradient f) ∧ ∀ z, 3 ≤ f z := by
  intro f
  let g := fun z : ℝ => 2 * z - 8 * z / (1 + z ^ 2) ^ 2
  let g' := fun z : ℝ => 2 + 8 * ((3 * z ^ 2 - 1) / (1 + z ^ 2) ^ 3)
  have hd (z : ℝ) : HasGradientAt f (g z) z := by
    have h := (hasDerivAt_id' z).fun_pow 2
    apply HasDerivAt.hasGradientAt'
    refine (h.fun_add ((hasDerivAt_const z (4 : ℝ)).fun_div (h.const_add 1)
      (by positivity))).congr_deriv ?_
    unfold g
    ring
  have hd' (z : ℝ) : HasDerivAt g (g' z) z := by
    have h := hasDerivAt_id' z
    refine ((h.const_mul 2).fun_sub ((h.const_mul 8).fun_div
      (((h.fun_pow 2).const_add 1).fun_pow 2) (by positivity))).congr_deriv ?_
    unfold g'
    field_simp
    ring
  have hbound (z : ℝ) : |g' z| ≤ 10 := by
    have h : |(3 * z ^ 2 - 1) / (1 + z ^ 2) ^ 3| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + z ^ 2) ^ 3), div_le_one (by positivity)]
      rw [abs_le]
      constructor <;> linarith [sq_nonneg z, sq_nonneg (z ^ 2), sq_nonneg (z ^ 3)]
    unfold g'
    exact abs_le.mpr (by constructor <;> linarith [abs_le.mp h])
  have hdist (x y : ℝ) (hxy : x < y) : dist (g x) (g y) ≤ 10 * dist x y := by
    obtain ⟨z, _, hz⟩ := exists_hasDerivAt_eq_slope g g' hxy
      (fun t _ => (hd' t).continuousAt.continuousWithinAt) (fun t _ => hd' t)
    rw [dist_comm, dist_comm x, Real.dist_eq, Real.dist_eq,
      ← (eq_div_iff (sub_ne_zero.mpr hxy.ne')).mp hz, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound z) (abs_nonneg _)
  refine ⟨hd, LipschitzWith.of_dist_le_mul fun x y => ?_, fun z => ?_⟩
  · rw [(hd x).gradient, (hd y).gradient, NNReal.coe_ofNat]
    rcases lt_trichotomy x y with h | rfl | h
    · exact hdist _ _ h
    · simp
    · rw [dist_comm, dist_comm x]
      exact hdist _ _ h
  · unfold f
    field_simp
    linarith [sq_nonneg (z ^ 2 - 1)]

/-- The nonconvex bound controls the first `k` residuals from an arbitrary start. -/
theorem gradientDescent_double_well_rate (a : ℝ) {k : ℕ} (hk : 0 < k) :
    let f := fun z : ℝ => z ^ 2 + 4 / (1 + z ^ 2)
    let x := gradientDescent f 10⁻¹ a
    (Finset.range k).inf' (Finset.nonempty_range_iff.mpr hk.ne')
      (fun i => ‖gradient f (x i)‖ ^ 2) ≤ 20 * (f a - 3) / k ∧
      Tendsto (fun i => gradient f (x i)) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → 20 * (f a - 3) / ε ^ 2 ≤ k → ∃ i < k, ‖gradient f (x i)‖ ≤ ε := by
  intro f x
  obtain ⟨hg, hL, hb⟩ := gradientDescent_double_well_data
  have hd : Differentiable ℝ f := fun z => (hg z).differentiableAt
  have hs (i : ℕ) : x (i + 1) = x i - (↑(10 : ℝ≥0) : ℝ)⁻¹ • gradient f (x i) :=
    gradientDescent_succ f 10⁻¹ a i
  refine ⟨?_, gradientDescent_tendsto_gradient hd hL (by norm_num) hs hb, fun ε hε hc => ?_⟩
  · convert gradientDescent_min_norm_gradient_sq_le hd hL (by norm_num) hs hb hk using 2
    norm_num [x]
  · apply gradientDescent_exists_norm_gradient_le hd hL (by norm_num) hs hb hk hε
    norm_num [x]
    exact hc

/-- Starting at the stationary point, all gradients vanish but the objective stays
strictly above the attained minimum. -/
theorem gradientDescent_stationary_not_optimal :
    let f := fun z : ℝ => z ^ 2 + 4 / (1 + z ^ 2)
    let x := gradientDescent f 10⁻¹ 0
    ¬ ConvexOn ℝ univ f ∧ IsMinOn f univ 1 ∧
      ∀ i, x i = 0 ∧ gradient f (x i) = 0 ∧ f 1 < f (x i) := by
  intro f x
  obtain ⟨hg, _, hb⟩ := gradientDescent_double_well_data
  have hz : gradient f 0 = 0 := by
    rw [(hg 0).gradient]
    norm_num
  have hfix (i : ℕ) : x i = 0 :=
    Function.iterate_fixed (f := fun z => z - (10 : ℝ)⁻¹ • gradient f z) (by simp [hz]) i
  refine ⟨fun hc => ?_, isMinOn_iff.mpr fun y _ => ?_, fun i => ?_⟩
  · have h := add_inner_gradient_le_of_convexOn hc (mem_univ 0) (mem_univ 1)
      (hg 0).differentiableAt
    rw [hz, inner_zero_left] at h
    norm_num [f] at h
  · rw [show f 1 = 3 by norm_num [f]]
    exact hb y
  · rw [hfix, hz]
    norm_num [f]

end Optimlib.Examples

#print axioms Optimlib.gradientDescent
#print axioms Optimlib.gradientDescent_zero
#print axioms Optimlib.gradientDescent_succ
#print axioms Optimlib.eq_gradientDescent_of_step
#print axioms Optimlib.mul_gap_le_norm_gradient_sq_of_strongConvexOn
#print axioms Optimlib.gradientDescent_norm_gradient_sq_le
#print axioms Optimlib.gradientDescent_min_norm_gradient_sq_le
#print axioms Optimlib.gradientDescent_exists_norm_gradient_le
#print axioms Optimlib.gradientDescent_tendsto_gradient
#print axioms Optimlib.gradientDescent_gap_le_geometric
#print axioms Optimlib.gradientDescent_gap_le_epsilon
#print axioms Optimlib.gradientDescent_tendsto_gap
#print axioms Optimlib.gradientDescent_tendsto_of_strongConvexOn
#print axioms Optimlib.Examples.gradientDescent_quadratic_data
#print axioms Optimlib.Examples.gradientDescent_quadratic_rate
#print axioms Optimlib.Examples.gradientDescent_quadratic_zero_ratio
#print axioms Optimlib.Examples.gradientDescent_quadratic_critical_step
#print axioms Optimlib.Examples.gradientDescent_double_well_data
#print axioms Optimlib.Examples.gradientDescent_double_well_rate
#print axioms Optimlib.Examples.gradientDescent_stationary_not_optimal
