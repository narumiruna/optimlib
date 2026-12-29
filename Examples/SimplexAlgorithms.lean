import Optimlib

set_option autoImplicit false

open Optimlib.FrankWolfe
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SimplexAlgorithms

local notation "Space" => EuclideanSpace ℝ (Fin 3)
local notation "Δ" => probabilitySimplex (Fin 3)

noncomputable def center : Space := !₂[1, 1, -1]

noncomputable def objective : Space → ℝ := halfSquaredDist center

noncomputable def atom (i : Fin 3) : Space := EuclideanSpace.single i 1

noncomputable def weights (_ : Fin 3) : ℝ := 1 / 3

local notation "x₀" => barycenter atom weights

noncomputable def solution : Space := !₂[1 / 2, 1 / 2, 0]

theorem gradient_objective (x : Space) : gradient objective x = x - center :=
  (hasGradientAt_halfSquaredDist center x).gradient

theorem convex_objective : ConvexOn ℝ Δ objective := by
  have h := ((convexOn_dist center (convex_probabilitySimplex _)).pow
    (fun _ _ => dist_nonneg) 2).smul (show 0 ≤ (2 : ℝ)⁻¹ by norm_num)
  unfold objective halfSquaredDist
  simpa only [dist_eq_norm, Pi.pow_apply, smul_eq_mul, div_eq_inv_mul] using h

theorem smooth_model : IsSmoothModel atom objective 1 4 := by
  refine ⟨by norm_num, ?_, fun x _ => (hasGradientAt_halfSquaredDist center x).differentiableAt, ?_⟩
  · have h : convexHull ℝ (Set.range atom) ⊆ Metric.closedBall 0 1 := by
      refine convexHull_min ?_ (convex_closedBall _ _)
      rintro _ ⟨i, rfl⟩
      simp [Metric.mem_closedBall, atom, EuclideanSpace.single]
    have hd := Metric.diam_le_of_subset_closedBall zero_le_one h
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using pow_le_pow_left₀ Metric.diam_nonneg hd 2
  · rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    simp [gradient_objective]

theorem barycenter_atom (a : Fin 3 → ℝ) : barycenter atom a = WithLp.toLp 2 a := by
  ext i
  fin_cases i <;> simp [barycenter, atom, Fin.sum_univ_three]

theorem simplex_eq_hull : Δ = convexHull ℝ (Set.range atom) := by
  refine Set.Subset.antisymm (fun x hx => ?_) (convexHull_min ?_ (convex_probabilitySimplex _))
  · exact mem_convexHull_iff_exists_weights.mpr ⟨x.ofLp, hx, barycenter_atom x.ofLp⟩
  · rintro _ ⟨i, rfl⟩
    exact single_mem_probabilitySimplex i

theorem initial : IsWeights weights ∧ x₀ ∈ Δ := by
  have ha : IsWeights weights := by norm_num [IsWeights, weights, Fin.sum_univ_three]
  exact ⟨ha, simplex_eq_hull.symm ▸ ha.barycenter_mem atom⟩

theorem initial_oracles :
    IsLinearMinOracle Δ (gradient objective x₀) (atom 0) ∧
      IsFWAtom atom (gradient objective x₀) 0 ∧
      IsAwayAtom atom weights (gradient objective x₀) 2 := by
  have hs : IsFWAtom atom (gradient objective x₀) 0 := by
    norm_num [IsFWAtom, gradient_objective, center, barycenter_atom, weights, atom,
      EuclideanSpace.inner_single_right, Fin.forall_fin_succ]
  refine ⟨simplex_eq_hull.symm ▸ hs.isLinearMinOracle, hs, ?_⟩
  norm_num [IsAwayAtom, gradient_objective, center, barycenter_atom, weights, atom,
    EuclideanSpace.inner_single_right, Fin.forall_fin_succ]

theorem initial_gaps :
    frankWolfeGap objective x₀ (atom 0) = 2 / 3 ∧
      awayGap atom objective weights 2 = 4 / 3 ∧
      pairwiseGap atom objective weights 0 2 = 2 := by
  norm_num [frankWolfeGap, awayGap, pairwiseGap, gradient_objective, barycenter_atom,
    weights, center, inner_sub_right, atom, EuclideanSpace.inner_single_right,
    PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three]

theorem frankWolfe_update :
    let y := frankWolfeStep x₀ (atom 0) (frankWolfeStepSize 0)
    y = atom 0 ∧ y ∈ Δ ∧ objective y < objective x₀ := by
  intro y
  have hy : y = atom 0 := by norm_num [y, frankWolfeStep, frankWolfeStepSize]
  refine ⟨hy, frankWolfeStep_mem convex_objective.1 initial.2 initial_oracles.1.mem
    (frankWolfeStepSize_mem 0), ?_⟩
  rw [hy]
  norm_num [objective, halfSquaredDist, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    barycenter_atom, weights, center, atom, EuclideanSpace.single, PiLp.single_apply]

theorem away_update :
    let a := awayStepWeights atom objective 4 weights 0 2
    frankWolfeGap objective x₀ (atom 0) < awayGap atom objective weights 2 ∧
      awayStepSize atom objective 4 weights 0 2 = 1 / 3 ∧
      barycenter atom a = !₂[4 / 9, 4 / 9, 1 / 9] ∧
      barycenter atom a ∈ Δ ∧ objective (barycenter atom a) < objective x₀ := by
  intro a
  obtain ⟨_, hs, hv⟩ := initial_oracles
  obtain ⟨hd, he, _⟩ := initial_gaps
  have h : frankWolfeGap objective x₀ (atom 0) < awayGap atom objective weights 2 := by
    norm_num [hd, he]
  have hγ : awayStepSize atom objective 4 weights 0 2 = 1 / 3 := by
    norm_num [awayStepSize, hd, he, awayMax, weights]
  have ha := awayStepWeights_preserves atom objective smooth_model.pos initial.1 hs hv
  refine ⟨h, hγ, ?_, simplex_eq_hull.symm ▸ ha.barycenter_mem atom, ?_⟩
  · unfold a
    rw [awayStepWeights, ite_eq_left h, hγ, barycenter_atom]
    ext i
    fin_cases i <;> norm_num [awayWeights, weights]
  · refine (awayStep_decrease smooth_model initial.1 hs hv).trans_lt ?_
    rw [hγ, hd, he]
    norm_num

theorem pairwise_update :
    let a := pairwiseStepWeights atom objective 4 weights 0 2
    IsPairwiseTransfer atom objective 4 weights 0 2 ∧
      pairwiseStepSize atom objective 4 weights 0 2 = 1 / 3 ∧
      barycenter atom a = !₂[2 / 3, 1 / 3, 0] ∧
      barycenter atom a ∈ Δ ∧ objective (barycenter atom a) < objective x₀ := by
  intro a
  obtain ⟨_, hs, hv⟩ := initial_oracles
  have hd := initial_gaps.2.2
  have h : IsPairwiseTransfer atom objective 4 weights 0 2 := by
    norm_num [IsPairwiseTransfer, hd, weights]
  have hγ : pairwiseStepSize atom objective 4 weights 0 2 = 1 / 3 := min_eq_left h
  have ha := pairwiseStepWeights_preserves atom objective smooth_model.pos initial.1 hs hv
  refine ⟨h, hγ, ?_, simplex_eq_hull.symm ▸ ha.barycenter_mem atom, ?_⟩
  · unfold a
    rw [pairwiseStepWeights, hγ, barycenter_atom]
    ext i
    fin_cases i <;> norm_num [pairwiseWeights, weights]
  · refine (pairwiseStep_decrease smooth_model initial.1 hs hv).trans_lt ?_
    rw [hγ, hd]
    norm_num

theorem optimal : solution ∈ minimizers objective Δ := by
  rw [objective, mem_minimizers_halfSquaredDist_iff convex_objective.1]
  refine ⟨?_, fun y hy => ?_⟩
  · norm_num [solution, mem_probabilitySimplex, Fin.sum_univ_three, Fin.forall_fin_succ]
  · have hsum := hy.2
    norm_num [solution, center, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three] at hsum ⊢
    linarith only [hsum, hy.1 2]

theorem projection (x : Space) :
    proximalGradientStep objective (convexIndicator Δ) 1 x = solution := by
  rw [proximalGradientStep, prox_convexIndicator_eq_iff (probabilitySimplex_nonempty _)
    (isClosed_probabilitySimplex _) convex_objective.1 zero_lt_one,
    objective, projectedGradient_halfSquaredDist_iff]
  exact optimal

theorem projected_update :
    let y := proximalGradientStep objective (convexIndicator Δ) 1 x₀
    y = solution ∧ y ∈ Δ ∧ objective y < objective x₀ := by
  intro y
  rw [show y = solution from projection x₀]
  refine ⟨rfl, optimal.1, ?_⟩
  norm_num [objective, halfSquaredDist, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
    barycenter_atom, weights, center, solution]

theorem solution_oracle : IsLinearMinOracle Δ (gradient objective solution) (atom 0) := by
  rw [atom, isLinearMinOracle_single_iff]
  norm_num [gradient_objective, solution, center, Fin.forall_fin_succ]

theorem zero_certificates :
    frankWolfeGap objective solution (atom 0) = 0 ∧
      gradientMapping objective (convexIndicator Δ) 1 solution = 0 := by
  exact ⟨(frankWolfeGap_eq_zero_iff convex_objective optimal.1
    (hasGradientAt_halfSquaredDist center solution).differentiableAt solution_oracle).mpr optimal.2,
    (gradientMapping_eq_zero_iff_fixedPoint zero_lt_one _).mpr (projection solution)⟩

end Optimlib.Examples.SimplexAlgorithms

#print axioms Optimlib.Examples.SimplexAlgorithms.gradient_objective
#print axioms Optimlib.Examples.SimplexAlgorithms.convex_objective
#print axioms Optimlib.Examples.SimplexAlgorithms.smooth_model
#print axioms Optimlib.Examples.SimplexAlgorithms.barycenter_atom
#print axioms Optimlib.Examples.SimplexAlgorithms.simplex_eq_hull
#print axioms Optimlib.Examples.SimplexAlgorithms.initial
#print axioms Optimlib.Examples.SimplexAlgorithms.initial_oracles
#print axioms Optimlib.Examples.SimplexAlgorithms.initial_gaps
#print axioms Optimlib.Examples.SimplexAlgorithms.frankWolfe_update
#print axioms Optimlib.Examples.SimplexAlgorithms.away_update
#print axioms Optimlib.Examples.SimplexAlgorithms.pairwise_update
#print axioms Optimlib.Examples.SimplexAlgorithms.optimal
#print axioms Optimlib.Examples.SimplexAlgorithms.projection
#print axioms Optimlib.Examples.SimplexAlgorithms.projected_update
#print axioms Optimlib.Examples.SimplexAlgorithms.solution_oracle
#print axioms Optimlib.Examples.SimplexAlgorithms.zero_certificates
