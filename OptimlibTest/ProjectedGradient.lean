/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples

/-- For `min x` on the nonnegative half-line, start at `3` and take unit steps. -/
theorem projectedGradient_halfLine :
    ∃ x : ℕ → ℝ, x 0 = 3 ∧
      (∀ i, x (i + 1) ∈ minimizers (halfSquaredDist (x i - 1)) (Ici 0)) ∧
      (∀ i, 0 ≤ x i) ∧ ∀ k > 0, x k ≤ 9 / (2 * k) := by
  have hg (y : ℝ) : gradient id y = 1 := (hasDerivAt_id y).hasGradientAt'.gradient
  have hlip : LipschitzWith 1 (gradient (id : ℝ → ℝ)) :=
    LipschitzWith.of_dist_le_mul fun y z => by simp [hg]
  have hp : (0 : ℝ) ∈ minimizers id (Ici 0) := ⟨by simp, fun _ hy => hy⟩
  have ha : (3 : ℝ) ∈ Ici 0 := by norm_num
  obtain ⟨x, hx, hs⟩ := exists_projectedGradient id ((↑(1 : ℝ≥0) : ℝ)⁻¹) isClosed_Ici
    (convex_Ici _) ha
  have hx0 : x 0 ∈ Ici 0 := hx.symm ▸ ha
  refine ⟨x, hx, ?_, projectedGradient_mem hx0 hs, fun k hk => ?_⟩
  · simpa only [NNReal.coe_one, inv_one, hg, one_smul] using hs
  · have h := projectedGradient_gap_le (convexOn_id (convex_Ici _))
      (fun y _ => differentiableAt_id) hlip.lipschitzOnWith zero_lt_one hp hx0 hs hk
    norm_num [hx] at h
    exact h

/-- Even for the half-line example the bound is false at index zero. -/
theorem projectedGradient_zero_index :
    ∃ x : ℕ → ℝ, x 0 = 3 ∧
      (∀ i, x (i + 1) ∈ minimizers (halfSquaredDist (x i - 1)) (Ici 0)) ∧
      ¬ x 0 ≤ 9 / (2 * (0 : ℝ)) := by
  obtain ⟨x, hx, hs, _⟩ := projectedGradient_halfLine
  exact ⟨x, hx, hs, by norm_num [hx]⟩

/-- The unconstrained quadratic with smoothness bound `2` halves each iterate. -/
theorem gradientDescent_halving {k : ℕ} (hk : 0 < k) :
    halfSquaredDist (0 : ℝ) ((1 / 2) ^ k) ≤ 1 / k := by
  let f := halfSquaredDist (0 : ℝ)
  let x (i : ℕ) := (1 / 2 : ℝ) ^ i
  have hc : ConvexOn ℝ univ f := by
    unfold f halfSquaredDist
    simpa [Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using
      even_two.convexOn_pow.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hd : Differentiable ℝ f := fun y => (hasGradientAt_halfSquaredDist 0 y).differentiableAt
  have hg (y : ℝ) : gradient f y = y := by
    unfold f
    rw [(hasGradientAt_halfSquaredDist 0 y).gradient, sub_zero]
  have hlip : LipschitzWith 2 (gradient f) := by
    refine LipschitzWith.of_dist_le_mul fun y z => ?_
    rw [hg, hg, NNReal.coe_ofNat]
    linarith [dist_nonneg (x := y) (y := z)]
  have hp : (0 : ℝ) ∈ minimizers f univ := by
    rw [mem_minimizers_halfSquaredDist_iff convex_univ]
    simp
  have hs (i : ℕ) : x (i + 1) = x i - (↑(2 : ℝ≥0) : ℝ)⁻¹ • gradient f (x i) := by
    rw [hg, NNReal.coe_ofNat, smul_eq_mul]
    unfold x
    rw [pow_succ]
    ring
  have h := gradientDescent_gap_le hc hd hlip (by norm_num) hp hs hk
  norm_num [x, f, halfSquaredDist, ← div_div] at h ⊢
  exact h

/-- For the SOC projection of `(0,2)`, a unit step from any start gives `(1,1)`. -/
theorem projectedGradient_soc_one_step (a b : WithLp 2 (ℝ × ℝ)) :
    let K := secondOrderCone ℝ
    let z := WithLp.toLp 2 ((0 : ℝ), (2 : ℝ))
    let p := WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))
    b ∈ minimizers (halfSquaredDist (a - (1 : ℝ) • gradient (halfSquaredDist z) a))
      (K : Set _) ↔ b = p := by
  intro K z p
  have hp : p ∈ minimizers (halfSquaredDist z) (K : Set _) := by
    rw [mem_minimizers_iff_socFischerBurmeister, socFischerBurmeister_eq_zero_iff]
    norm_num [p, z, WithLp.prod_inner_apply]
  rw [projectedGradient_halfSquaredDist_iff]
  exact ⟨fun hb => (existsUnique_nearestPoint K.nonempty K.isClosed K.convex z).unique hb hp,
    fun h => h.symm ▸ hp⟩

end Optimlib.Examples

#print axioms Optimlib.exists_projectedGradient
#print axioms Optimlib.projectedGradient_mem
#print axioms Optimlib.projectedGradient_step_le
#print axioms Optimlib.projectedGradient_gap_le
#print axioms Optimlib.gradientDescent_gap_le
#print axioms Optimlib.hasGradientAt_halfSquaredDist
#print axioms Optimlib.projectedGradient_halfSquaredDist_iff
#print axioms Optimlib.Examples.projectedGradient_halfLine
#print axioms Optimlib.Examples.projectedGradient_zero_index
#print axioms Optimlib.Examples.gradientDescent_halving
#print axioms Optimlib.Examples.projectedGradient_soc_one_step
