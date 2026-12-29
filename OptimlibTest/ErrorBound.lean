import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib.Examples.ErrorBound

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "F" => (fun x : E => x 0 ^ 2 / 2)

private theorem rankOne_min {p : E} (hp : p 0 = 0) : IsMinOn F univ p := by
  refine isMinOn_iff.mpr fun x _ => ?_
  simp [hp]
  positivity

theorem rankOne_projection (x : E) :
    (!₂[0, x 1] : E) ∈ minimizers F univ ∧
      dist x !₂[0, x 1] = infDist x (minimizers F univ) ∧
      infDist x (minimizers F univ) = |x 0| := by
  have hp : (!₂[0, x 1] : E) ∈ minimizers F univ := ⟨mem_univ _, rankOne_min rfl⟩
  have hd : dist x !₂[0, x 1] = |x 0| := by
    simp [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
  have he : infDist x (minimizers F univ) = |x 0| := by
    refine le_antisymm ((infDist_le_dist_of_mem hp).trans hd.le)
      ((le_infDist ⟨_, hp⟩).mpr fun y hy => ?_)
    have h := eq_of_mem_minimizers hy hp
    have hy0 : y 0 = 0 := by simpa using h
    rw [dist_eq_norm]
    simpa [hy0, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  exact ⟨hp, hd.trans he.symm, he⟩

theorem rankOne_fenchelGap (x : E) :
    fenchelGap (fun _ : E => 0) (fun t : ℝ => ↑(t ^ 2 / 2 : ℝ))
      (EuclideanSpace.proj 0).toLinearMap x 0 =
      ↑(infDist x (minimizers F univ) ^ 2 / 2 : ℝ) := by
  have hm : (⨅ t : ℝ, ((t ^ 2 / 2 : ℝ) : EReal)) = 0 := by
    refine le_antisymm (iInf_le_of_le 0 (by norm_num)) (le_iInf fun t => ?_)
    exact EReal.coe_nonneg.mpr (by positivity)
  rw [(rankOne_projection x).2.2, sq_abs]
  simp [fenchelGap, fenchelDual, fenchelConjugate_zero, hm]

private theorem rankOne_grad (x : E) : HasGradientAt F !₂[x 0, 0] x := by
  let A : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h : HasDerivAt (fun t : ℝ => t ^ 2 / 2) (A x) (A x) := by
    refine (((hasDerivAt_id' (A x)).fun_pow 2).div_const 2).congr_deriv ?_
    ring
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h.comp_hasFDerivAt x A.hasFDerivAt using 1
  · rfl
  ext y
  change ⟪(!₂[x 0, 0] : E), y⟫ = x 0 * y 0
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem rankOne_diff : Differentiable ℝ F := fun x => (rankOne_grad x).differentiableAt

private theorem rankOne_convex : ConvexOn ℝ univ F := by
  apply (convexOn_iff_gradient_monotone isOpen_univ convex_univ rankOne_diff.differentiableOn).mpr
  intro x _ y _
  rw [(rankOne_grad x).gradient, (rankOne_grad y).gradient]
  simpa [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, sq] using sq_nonneg (x 0 - y 0)

theorem rankOne_bounds :
    HasSolutionQuadraticGrowth F 0 1 ∧ HasRestrictedSecant F (1 / 2) ∧
      HasGradientErrorBound F 2 ∧ HasPL F 0 (1 / 4) := by
  have h0 : F 0 = 0 := by simp
  have hp := rankOne_min (p := 0) rfl
  have hg : HasSolutionQuadraticGrowth F (F 0) 1 := by
    refine ⟨⟨0, mem_univ _, hp⟩, fun x => ?_⟩
    rw [h0, sub_zero, (rankOne_projection x).2.2, sq_abs, one_mul]
  have hr := hg.restrictedSecant rankOne_convex rankOne_diff hp
  have hb : HasGradientErrorBound F 2 := by
    simpa using hr.gradientErrorBound rankOne_convex rankOne_diff (by norm_num)
  refine ⟨h0 ▸ hg, hr, hb, ?_⟩
  simpa only [h0, show (2 : ℝ) * 2 = 4 by norm_num] using
    hb.pl rankOne_convex rankOne_diff hp (by norm_num)

theorem rankOne_not_strong (m : ℝ) (hm : 0 < m) :
    ¬ StrongConvexOn univ m F ∧
      ¬ ∀ x y : E, m * ‖x - y‖ ^ 2 ≤ ⟪gradient F x - gradient F y, x - y⟫ := by
  have hn : ¬ StrongConvexOn univ m F := by
    intro h
    have he : (0 : E) = !₂[0, 1] := minimizers_subsingleton (h.strictConvexOn hm)
      ⟨mem_univ _, rankOne_min rfl⟩ ⟨mem_univ _, rankOne_min rfl⟩
    simpa using congrArg (fun x : E => x 1) he
  exact ⟨hn, fun h => hn ((strongConvexOn_iff_gradient_strongly_monotone isOpen_univ
    convex_univ rankOne_diff.differentiableOn).mpr fun x _ y _ => h x y)⟩

theorem rankOne_descent :
    let x := gradientDescent F 1 !₂[1, 1]
    F (x 1) = 0 ∧ Tendsto x atTop (𝓝 !₂[0, 1]) ∧
      (0 : E) ∈ minimizers F univ ∧ ¬ Tendsto x atTop (𝓝 0) := by
  intro x
  have hl : LipschitzWith 1 (gradient F) := by
    refine lipschitzWith_iff_norm_sub_le.mpr fun a b => ?_
    rw [(rankOne_grad a).gradient, (rankOne_grad b).gradient, NNReal.coe_one, one_mul]
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs] using
      PiLp.norm_apply_le (a - b) 0
  have hpl : HasPL F (F 0) 1 := by
    intro y
    rw [(rankOne_grad y).gradient]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith
  have hs (i : ℕ) : x (i + 1) = x i - (↑(1 : ℝ≥0) : ℝ)⁻¹ • gradient F (x i) := by
    rw [NNReal.coe_one, inv_one]
    exact gradientDescent_succ _ _ _ _
  have hg := gradientDescent_gap_le_geometric_of_pl rankOne_diff hl hs zero_lt_one le_rfl hpl 1
  have hp := rankOne_min (p := 0) rfl
  obtain ⟨y, _, ht, hd⟩ := gradientDescent_exists_tendsto_of_pl rankOne_diff hl hs
    zero_lt_one le_rfl hp hpl
  have hxy : x 1 = y := dist_le_zero.mp (by simpa using hd 1)
  have he : y = !₂[0, 1] := by
    rw [← hxy, hs 0, (rankOne_grad _).gradient]
    ext j
    fin_cases j <;> norm_num [x]
  rw [he] at ht
  refine ⟨le_antisymm ?_ (by positivity), ht, ⟨mem_univ _, hp⟩, fun h => ?_⟩
  · simpa using hg
  · simpa using congrArg (fun y : E => y 1) (tendsto_nhds_unique ht h)

theorem quartic_no_local_growth :
    let f := fun x : ℝ => x ^ 4
    ¬ ∃ α > 0, ∀ᶠ x in 𝓝 0, α * infDist x (minimizers f univ) ^ 2 / 2 ≤ f x - f 0 := by
  intro f
  have hm : minimizers f univ = {0} := by
    ext x
    constructor
    · intro hx
      have h := isMinOn_iff.mp hx.2 0 (mem_univ _)
      simpa [f] using le_antisymm h (show f 0 ≤ f x by simp [f]; positivity)
    · rintro (rfl : x = 0)
      exact ⟨mem_univ _, isMinOn_iff.mpr fun y _ => by simp [f]; positivity⟩
  rintro ⟨α, hα, hg⟩
  have hs : ∀ᶠ x : ℝ in 𝓝 0, x ^ 2 < α / 2 :=
    (continuousAt_pow (0 : ℝ) 2).eventually (eventually_lt_nhds (by simp; positivity))
  obtain ⟨x, ⟨hx, hx'⟩, hpos⟩ := (((hg.and hs).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  rw [hm, infDist_singleton, dist_zero_right, Real.norm_eq_abs, sq_abs] at hx
  have hx0 : 0 < x := hpos
  unfold f at hx
  linarith only [hx, mul_lt_mul_of_pos_right hx' (sq_pos_of_pos hx0)]

theorem no_minimum (a : ℝ) :
    ¬ HasSolutionQuadraticGrowth Real.exp 0 a ∧
    ¬ HasRestrictedSecant Real.exp a ∧ ¬ HasGradientErrorBound Real.exp a := by
  have he : ¬ (minimizers Real.exp univ).Nonempty := by
    rintro ⟨p, _, hp⟩
    exact (Real.exp_lt_exp.mpr (sub_lt_self p one_pos)).not_ge (hp (mem_univ (p - 1)))
  exact ⟨fun h => he h.1, fun h => he h.1, fun h => he h.1⟩

end Optimlib.Examples.ErrorBound

#print axioms Optimlib.HasSolutionQuadraticGrowth
#print axioms Optimlib.HasRestrictedSecant
#print axioms Optimlib.HasGradientErrorBound
#print axioms Optimlib.HasPL
#print axioms Optimlib.HasSolutionQuadraticGrowth.restrictedSecant
#print axioms Optimlib.HasRestrictedSecant.gradientErrorBound
#print axioms Optimlib.HasGradientErrorBound.pl
#print axioms Optimlib.Examples.ErrorBound.rankOne_projection
#print axioms Optimlib.Examples.ErrorBound.rankOne_fenchelGap
#print axioms Optimlib.Examples.ErrorBound.rankOne_bounds
#print axioms Optimlib.Examples.ErrorBound.rankOne_not_strong
#print axioms Optimlib.Examples.ErrorBound.rankOne_descent
#print axioms Optimlib.Examples.ErrorBound.quartic_no_local_growth
#print axioms Optimlib.Examples.ErrorBound.no_minimum
