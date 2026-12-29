import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal Topology

namespace Optimlib.Examples.PLGradientDescent

theorem constant_large_modulus (c : ℝ) :
    let f := fun _ : ℝ => c
    HasPL f c 2 ∧ (∀ x, infDist x (minimizers f univ) = 0) ∧
      (∃ α > 0, HasSolutionQuadraticGrowth f c α) ∧
      (∃ β > 0, HasRestrictedSecant f β) ∧ (∃ κ > 0, HasGradientErrorBound f κ) := by
  intro f
  have hp (x : ℝ) : IsMinOn f univ x := isMinOn_iff.mpr fun _ _ => le_refl c
  have hpl : HasPL f c 2 := fun _ => by simp [f]
  have hg : gradient f = fun _ => 0 := funext fun x => gradient_const x c
  have hl : LipschitzWith 1 (gradient f) := by
    rw [hg]
    exact LipschitzWith.of_dist_le_mul fun x y => by simp
  have he := solution_error_bounds_tfae (convexOn_const c convex_univ) (differentiable_const c)
    hl zero_lt_one (hp 0)
  have h : ∃ μ > 0, HasPL f (f 0) μ := ⟨2, by norm_num, hpl⟩
  exact ⟨hpl, fun x => infDist_zero_of_mem ⟨mem_univ _, hp x⟩,
    (he.out 4 1).mp h, (he.out 4 2).mp h, (he.out 4 3).mp h⟩

theorem halfSquaredDist_rate (a : ℝ) (k : ℕ) :
    let f := halfSquaredDist (0 : ℝ)
    let x := gradientDescent f 2⁻¹ a
    f (x k) ≤ (1 / 2) ^ k * f a ∧
      HasSolutionQuadraticGrowth f 0 (2 * (1 - Real.sqrt (1 / 2)) ^ 2) := by
  intro f x
  have hd : Differentiable ℝ f := fun z => (hasGradientAt_halfSquaredDist 0 z).differentiableAt
  have hg : gradient f = id := funext fun z => by
    simpa using (hasGradientAt_halfSquaredDist (0 : ℝ) z).gradient
  have hl : LipschitzWith 2 (gradient f) := by
    rw [hg]
    exact LipschitzWith.id.weaken (by norm_num)
  have hp : IsMinOn f univ 0 := isMinOn_iff.mpr fun z _ => by
    simp [f, halfSquaredDist]
    positivity
  have hpl : HasPL f (f 0) 1 := by
    intro z
    rw [hg]
    simp [f, halfSquaredDist]
    linarith
  have hs (i : ℕ) : x (i + 1) = x i - (↑(2 : ℝ≥0) : ℝ)⁻¹ • gradient f (x i) :=
    gradientDescent_succ f 2⁻¹ a i
  have h0 : f 0 = 0 := by simp [f, halfSquaredDist]
  have hr : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  constructor
  · simpa only [NNReal.coe_ofNat, hr, h0, sub_zero, x, gradientDescent_zero] using
      gradientDescent_gap_le_geometric_of_pl hd hl hs zero_lt_one (by norm_num) hpl k
  · simpa only [NNReal.coe_ofNat, hr, h0] using
      hpl.solutionQuadraticGrowth hd hl zero_lt_one (by norm_num) hp

theorem stationary_not_pl :
    let f := fun x : ℝ => (1 + x ^ 2) / 2 - Real.log ((1 + x ^ 2) / 2)
    Differentiable ℝ f ∧ LipschitzWith 3 (gradient f) ∧ IsMinOn f univ 1 ∧
      gradient f 0 = 0 ∧ f 1 < f 0 ∧ (¬ ∃ μ > 0, HasPL f (f 1) μ) ∧
      ∀ k : ℕ, f (gradientDescent f 3⁻¹ 0 k) - f 1 = f 0 - f 1 := by
  intro f
  let g (x : ℝ) := 2 * x / (1 + x ^ 2)
  have hd (x : ℝ) : HasGradientAt f (x - g x) x := by
    have h := (((hasDerivAt_id' x).fun_pow 2).const_add 1).div_const 2
    apply HasDerivAt.hasGradientAt'
    refine (h.fun_sub (h.log (by positivity))).congr_deriv ?_
    unfold g
    field_simp
    ring
  have hl : LipschitzWith 2 g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have hb : |1 - x * y| ≤ (1 + x ^ 2) * (1 + y ^ 2) := by
      rw [abs_le]
      constructor <;> linarith [sq_nonneg (x - y), sq_nonneg (x + y), sq_nonneg (x * y),
        sq_nonneg x, sq_nonneg y]
    have he : g x - g y = 2 * (x - y) * (1 - x * y) / ((1 + x ^ 2) * (1 + y ^ 2)) := by
      unfold g
      field_simp
      ring
    rw [Real.dist_eq, he, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity),
      abs_of_pos (by positivity : 0 < (1 + x ^ 2) * (1 + y ^ 2)), NNReal.coe_ofNat,
      Real.dist_eq, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have h1 : f 1 = 1 := by norm_num [f]
  have hgap : f 1 < f 0 := by
    rw [h1]
    norm_num [f]
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)]
  have hz : gradient f 0 = 0 := by simp [(hd 0).gradient, g]
  refine ⟨fun x => (hd x).differentiableAt, ?_, isMinOn_iff.mpr fun y _ => ?_, hz, hgap, ?_, ?_⟩
  · rw [show gradient f = fun x => id x - g x from funext fun x => (hd x).gradient]
    exact (LipschitzWith.id.sub hl).weaken (by norm_num)
  · rw [h1]
    unfold f
    linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + y ^ 2) / 2)]
  · rintro ⟨μ, hμ, hpl⟩
    have h := hpl 0
    rw [hz, norm_zero, zero_pow (by decide)] at h
    exact (mul_pos (mul_pos two_pos hμ) (sub_pos.mpr hgap)).not_ge h
  · intro k
    have h : gradientDescent f 3⁻¹ 0 k = 0 :=
      Function.iterate_fixed (f := fun z => z - (3 : ℝ)⁻¹ • gradient f z) (by simp [hz]) k
    rw [h]

end Optimlib.Examples.PLGradientDescent

#print axioms Optimlib.gradientDescent_gap_le_geometric_of_pl
#print axioms Optimlib.gradientDescent_exists_tendsto_of_pl
#print axioms Optimlib.HasPL.solutionQuadraticGrowth
#print axioms Optimlib.solution_error_bounds_tfae
#print axioms Optimlib.Examples.PLGradientDescent.constant_large_modulus
#print axioms Optimlib.Examples.PLGradientDescent.halfSquaredDist_rate
#print axioms Optimlib.Examples.PLGradientDescent.stationary_not_pl
