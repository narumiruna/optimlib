import Optimlib

set_option autoImplicit false

open Set
open scoped NNReal

namespace Optimlib.Examples.BacktrackingFISTA

theorem extrapolate_outside :
    let f := fun x : ℝ => x
    let g := convexIndicator (Ici (0 : ℝ))
    ∃ M x j, ProximalBacktracking f g 2 M (acceleratedExtrapolate x) x j ∧
      M 0 = 1 ∧ x 0 = 2 ∧ x 1 = 1 ∧ x 2 = 0 ∧ acceleratedExtrapolate x 2 = -1 / 4 ∧
      acceleratedExtrapolate x 2 ∉ effectiveDomain g ∧
      ProximalModelAccepts f g (acceleratedExtrapolate x 2) 1 ∧
      x 3 = 0 ∧ x 3 ∈ effectiveDomain g := by
  intro f g
  have hd : Differentiable ℝ f := differentiable_id
  have hgrad : gradient f = fun _ => 1 :=
    funext fun z => (hasDerivAt_id' z).hasGradientAt'.gradient
  have hl : LipschitzWith 0 (gradient f) := hgrad.symm ▸ LipschitzWith.const _
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingFISTA (g := g) hd hl
    (by norm_num : (1 : ℝ) < 2) zero_lt_one 2
  have hfix (i : ℕ) : M i = 1 := (h.fixed hd hl (by simp [hM]) i).trans hM
  have hs (i : ℕ) : x (i + 1) = prox g 1 (acceleratedExtrapolate x i - 1) := by
    rw [(h.step i).update, hfix, proximalGradientStep, hgrad]
    simp
  have proj (a b : ℝ) : prox g 1 a = b ↔
      0 ≤ b ∧ ∀ w : ℝ, 0 ≤ w → 0 ≤ (w - b) * (b - a) := by
    rw [prox_convexIndicator_eq_iff nonempty_Ici isClosed_Ici (convex_Ici _) zero_lt_one,
      mem_minimizers_halfSquaredDist_iff (convex_Ici _)]
    simp
  have h1 : x 1 = 1 := by
    rw [show 1 = 0 + 1 from rfl, hs, proj, acceleratedExtrapolate_zero, hx]
    norm_num
  have h2 : x 2 = 0 := by
    rw [show 2 = 1 + 1 from rfl, hs, proj, acceleratedExtrapolate]
    norm_num [h1]
  have hy : acceleratedExtrapolate x 2 = -1 / 4 := by
    norm_num [acceleratedExtrapolate, h1, h2]
  have h3 : x 3 = 0 := by
    rw [show 3 = 2 + 1 from rfl, hs, proj, hy]
    norm_num
  refine ⟨M, x, j, h, hM, hx, h1, h2, hy, by norm_num [g, hy], ?_, h3, by simp [g, h3]⟩
  have ha : ProximalModelAccepts f g (acceleratedExtrapolate x 2) (M (2 + 1)) := by
    rw [(h.step 2).curvature]
    exact (h.step 2).least.1
  rwa [hfix] at ha

theorem quadratic_data :
    let f := fun z : ℝ => z ^ 2 / 2
    ConvexOn ℝ univ f ∧ Differentiable ℝ f ∧ gradient f = id ∧
      LipschitzWith 1 (gradient f) := by
  intro f
  have hg (z : ℝ) : HasGradientAt f z z := by
    apply HasDerivAt.hasGradientAt'
    refine (((hasDerivAt_id' z).fun_pow 2).div_const 2).congr_deriv ?_
    ring
  have h : gradient f = id := funext fun z => (hg z).gradient
  refine ⟨?_, fun z => (hg z).differentiableAt, h, by rw [h]; exact LipschitzWith.id⟩
  simpa [f, div_eq_inv_mul] using
    (even_two.convexOn_pow (𝕜 := ℝ)).smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)

theorem infeasible_start :
    let f := fun z : ℝ => z ^ 2 / 2
    let g := convexIndicator (Ici (0 : ℝ))
    let F := compositeValue f g
    ∃ M x j, ProximalBacktracking f g 2 M (acceleratedExtrapolate x) x j ∧
      M 0 = 1 / 2 ∧ x 0 = -2 ∧ x 0 ∉ effectiveDomain g ∧ M 0 < M 1 ∧
      acceleratedPotential F (1 / M 0) x 0 0 = 4 ∧
      (∀ k, 0 < k → x k ∈ effectiveDomain g ∧
        F (x k) - F 0 ≤ 8 * M k / ((k : ℝ) + 1) ^ 2) ∧
      (∀ k, 3 ≤ k → F (x k) - F 0 ≤ 1) := by
  intro f g F
  obtain ⟨hc, hd, hgrad, hl⟩ := quadratic_data
  have hg : IsProperFunction g := isProperFunction_convexIndicator_iff.mpr nonempty_Ici
  have hgc : Convex ℝ (realEpigraph g) := convex_realEpigraph_convexIndicator (convex_Ici _)
  have hgl : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_Ici.prod isClosed_Ici
  have hp : 0 ∈ minimizers F (effectiveDomain g) := by
    rw [effectiveDomain_convexIndicator]
    refine ⟨self_mem_Ici, isMinOn_iff.mpr fun y hy => ?_⟩
    simp [F, compositeValue, f, g, convexIndicator, hy]
    positivity
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingFISTA (g := g) hd hl
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2) (-2)
  refine ⟨M, x, j, h, hM, hx, by norm_num [g, hx], ?_,
    by norm_num [acceleratedPotential, hx], fun k hk => ⟨h.mem hg hgc hgl hk, ?_⟩, ?_⟩
  · have ha : ProximalModelAccepts f g (acceleratedExtrapolate x 0) (M (0 + 1)) := by
      rw [(h.step 0).curvature]
      exact (h.step 0).least.1
    have h1 := h.mem hg hgc hgl (Nat.succ_pos 0)
    rw [effectiveDomain_convexIndicator, mem_Ici] at h1
    dsimp only [ProximalModelAccepts] at ha
    rw [← (h.step 0).update, acceleratedExtrapolate_zero, hx, hgrad] at ha
    norm_num [f, Real.norm_eq_abs, sq_abs] at ha
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_right (hle.trans_eq hM) (sq_nonneg (x 1 + 2))]
  · have hgap := h.fista_gap_le hc hd hg hgc hgl hp hk
    refine hgap.trans_eq ?_
    norm_num [hx]
    ring
  · intro k hk
    apply h.fista_gap_le_epsilon hc hd hl hg hgc hgl hp (by omega : 0 < k) zero_lt_one
    rw [Real.sqrt_le_iff]
    norm_num [hM, hx]
    have h' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    constructor <;> nlinarith

theorem not_antitone :
    let f := fun z : ℝ => z ^ 2 / 2
    ∃ M x j, ProximalBacktracking f (fun _ => 0) 2 M (acceleratedExtrapolate x) x j ∧
      M 0 = 5 / 4 ∧ x 0 = 1 ∧ x = acceleratedProximalGradient f (fun _ => 0) (4 / 5) 1 ∧
      x 3 = 0 ∧ x 4 = -2 / 625 ∧ ¬ Antitone (fun i => f (x i)) := by
  intro f
  obtain ⟨_, hd, hgrad, hl⟩ := quadratic_data
  obtain ⟨M, x, j, hM, hx, h⟩ := exists_backtrackingFISTA (g := fun _ => 0) hd hl
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 5 / 4) 1
  have hfix := h.fista_eq_acceleratedProximalGradient hd hl (by norm_num [hM])
  norm_num [hM, hx] at hfix
  have hs (i : ℕ) : x (i + 1) = acceleratedExtrapolate x i / 5 := by
    rw [hfix, acceleratedProximalGradient_succ_of_zero _ (by norm_num : (0 : ℝ) < 4 / 5)]
    rw [hgrad, id, smul_eq_mul]
    ring
  have h1 : x 1 = 1 / 5 := by rw [show 1 = 0 + 1 from rfl, hs, acceleratedExtrapolate_zero, hx]
  have h2 : x 2 = 1 / 25 := by
    rw [show 2 = 1 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h1]
  have h3 : x 3 = 0 := by
    rw [show 3 = 2 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h1, h2]
  have h4 : x 4 = -2 / 625 := by
    rw [show 4 = 3 + 1 from rfl, hs, acceleratedExtrapolate]
    norm_num [h2, h3]
  refine ⟨M, x, j, h, hM, hx, hfix, h3, h4, fun hanti => ?_⟩
  have hbad := hanti (show 3 ≤ 4 by decide)
  norm_num [f, h3, h4] at hbad

end Optimlib.Examples.BacktrackingFISTA

#print axioms Optimlib.exists_backtrackingFISTA
#print axioms Optimlib.ProximalBacktracking.fista_eq_acceleratedProximalGradient
#print axioms Optimlib.ProximalBacktracking.fista_potential_le
#print axioms Optimlib.ProximalBacktracking.fista_gap_le
#print axioms Optimlib.ProximalBacktracking.fista_gap_le_uniform
#print axioms Optimlib.ProximalBacktracking.fista_gap_le_epsilon
#print axioms Optimlib.Examples.BacktrackingFISTA.extrapolate_outside
#print axioms Optimlib.Examples.BacktrackingFISTA.quadratic_data
#print axioms Optimlib.Examples.BacktrackingFISTA.infeasible_start
#print axioms Optimlib.Examples.BacktrackingFISTA.not_antitone
