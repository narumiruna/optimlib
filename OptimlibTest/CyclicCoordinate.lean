import Optimlib

set_option autoImplicit false

open Metric Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples.CyclicCoordinate

abbrev Space := EuclideanSpace ℝ (Fin 2)

noncomputable def design : Space →L[ℝ] ℝ := innerSL ℝ !₂[1, 1]

noncomputable def blocks (_ : Fin 2) (u : ℝ) : EReal := ↑((1 : ℝ) * |u|)

def order : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl _

local notation "f" => lassoSmooth design 2
local notation "P" => lassoObjective design 2 1
local notation "F" => compositeValue f (separableSum blocks)
local notation "S" => minimizers F (effectiveDomain (separableSum blocks))
local notation "p" => (!₂[0, 1] : Space)

private theorem design_apply (w : Space) : design w = w 0 + w 1 := by
  norm_num [design, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

private theorem design_adjoint (y : ℝ) (i : Fin 2) : design.adjoint y i = y := by
  have hi : design (EuclideanSpace.single i 1) = 1 := by
    fin_cases i <;> norm_num [design_apply, EuclideanSpace.single, PiLp.single_apply]
  simpa only [hi, Real.inner_apply, EuclideanSpace.inner_single_left, map_one, one_mul, mul_one]
    using design.adjoint_inner_right (EuclideanSpace.single i 1) y

private theorem norm_design : ‖design‖ ^ 2 = 2 := by
  rw [design, innerSL_apply_norm]
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

private theorem step_size : (↑(‖design‖₊ ^ 2) : ℝ) * (1 / 2) ≤ 1 := by
  norm_num [norm_design]

private theorem penalty_eq : separableSum blocks = lassoPenalty 1 :=
  separableSum_lassoPenalty (Fin 2) 1

private theorem objective_eq : F = P := by rw [penalty_eq, compositeValue_lassoSmooth]

private theorem feasible (x : Space) : x ∈ effectiveDomain (separableSum blocks) := by
  rw [penalty_eq, show effectiveDomain (lassoPenalty 1 : Space → EReal) = univ from
    effectiveDomain_coe _]
  exact mem_univ _

private theorem optimal : p ∈ S := by
  rw [penalty_eq, mem_minimizers_lassoSmooth_iff, lasso_minimizer_iff _ _ zero_lt_one,
    mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
  intro i
  fin_cases i <;> norm_num [design_apply, design_adjoint]

private theorem value (w : Space) : P w = (w 0 + w 1 - 2) ^ 2 / 2 + (|w 0| + |w 1|) := by
  have h : VectorNorm.l1 (Fin 2) w = |w 0| + |w 1| := Fin.sum_univ_two (fun i => |w i|)
  simp [lassoObjective, design_apply, Real.norm_eq_abs, h]

private theorem first_step (x : Space) :
    cyclicPrefix f blocks (1 / 2) order x 1 = blockCoordinateStep f blocks (1 / 2) x 0 := by
  rw [cyclicPrefix_succ order x (show 0 < Fintype.card (Fin 2) by decide)]
  rfl

private theorem sweep_eq (x : Space) :
    cyclicSweep f blocks (1 / 2) order x =
      blockCoordinateStep f blocks (1 / 2) (blockCoordinateStep f blocks (1 / 2) x 0) 1 := by
  change cyclicPrefix f blocks (1 / 2) order x (1 + 1) = _
  rw [cyclicPrefix_succ order x (by decide), first_step]
  rfl

private theorem update (x : Space) (i : Fin 2) :
    blockCoordinateStep f blocks (1 / 2) x i =
      blockReplace x i (softThreshold (1 / 2) (x i - (x 0 + x 1 - 2) / 2)) := by
  unfold blocks
  rw [blockCoordinateStep_lasso design 2 zero_lt_one (by norm_num), design_adjoint,
    design_apply, mul_one, div_mul_eq_mul_div, one_mul]

theorem latest_point :
    let y := cyclicSweep f blocks (1 / 2) order 0
    let z := proximalGradientStep f (lassoPenalty 1) (1 / 2) 0
    y = !₂[1 / 2, 1 / 4] ∧ z = !₂[1 / 2, 1 / 2] ∧ y ≠ z ∧
      cyclicSweepEnergy f blocks (1 / 2) order 0 = 5 / 16 := by
  intro y z
  have h₁ : blockCoordinateStep f blocks (1 / 2) 0 0 = !₂[1 / 2, 0] := by
    rw [update]
    ext i
    fin_cases i <;> norm_num [softThreshold]
  have hy : y = !₂[1 / 2, 1 / 4] := by
    rw [show y = _ from sweep_eq 0, h₁, update]
    ext i
    fin_cases i <;> norm_num [softThreshold]
  have hz : z = !₂[1 / 2, 1 / 2] := by
    ext i
    unfold z
    rw [proximalGradientStep_lasso design 2 zero_lt_one (by norm_num)]
    fin_cases i <;> norm_num [design_adjoint, softThreshold]
  refine ⟨hy, hz, ?_, ?_⟩
  · intro he
    rw [hy, hz] at he
    have hi := congrArg (fun w : Space => w 1) he
    norm_num at hi
  · unfold y at hy
    rw [cyclicSweepEnergy_eq, hy]
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]

theorem missing_block :
    let x : Space := !₂[0, 2]
    let y := cyclicPrefix f blocks (1 / 2) order x 1
    y = x ∧ ¬ ∃ v ∈ convexSubdiff (compositeObjective f (separableSum blocks)) y,
      ‖v‖ ≤ cyclicSweepConstant (Fin 2) (1 / 2) 2 * ‖y - x‖ := by
  intro x y
  have hy : y = x := by
    rw [show y = _ from first_step x, update]
    ext i
    fin_cases i <;> norm_num [x, softThreshold]
  refine ⟨hy, ?_⟩
  rw [hy, sub_self, norm_zero, mul_zero]
  rintro ⟨v, hv, h⟩
  have hv₀ := norm_le_zero_iff.mp h
  have hg : IsProperFunction (separableSum blocks) := by
    rw [penalty_eq]; exact isProperFunction_lassoPenalty _ _
  rw [hv₀, zero_mem_convexSubdiff_iff (isProperFunction_compositeObjective hg),
    isMinOn_compositeObjective_iff hg] at hv
  have hn : F x ≤ F p := hv.2 optimal.1
  rw [objective_eq, value, value] at hn
  norm_num [x] at hn

theorem zero_radius (k : ℕ) :
    let y := cyclicCoordinate f blocks (1 / 2) order p k
    P y = P p ∧ infDist y S = 0 := by
  intro y
  have hr (z : Space) (hz : z ∈ compositeSublevel f (separableSum blocks) (F p)) :
      infDist z S ≤ 0 := by
    exact (infDist_zero_of_mem (show z ∈ S from ⟨hz.1, fun _ hw => hz.2.trans (optimal.2 hw)⟩)).le
  have h := cyclicCoordinate_gap_le (g := blocks) order p (convexOn_lassoSmooth design 2)
    (differentiable_lassoSmooth design 2) (lipschitzWith_gradient_lassoSmooth design 2)
    (fun _ => isProperFunction_mul_abs 1) (fun _ => convex_realEpigraph_mul_abs zero_le_one)
    (fun _ => lowerSemicontinuous_mul_abs 1) (by norm_num) step_size optimal optimal.1 hr k
  have hy : F y ≤ F p := by simpa [y] using h
  have he := le_antisymm hy (optimal.2 (feasible y))
  rw [objective_eq] at he
  exact ⟨he, le_antisymm (hr y ⟨feasible y, hy⟩) infDist_nonneg⟩

theorem rank_deficient :
    ¬ Function.Injective design ∧ p ∈ S ∧ (!₂[1, 0] : Space) ∈ S ∧ p ≠ (!₂[1, 0] : Space) := by
  have hne : p ≠ (!₂[1, 0] : Space) := by
    intro he
    have hi := congrArg (fun w : Space => w 0) he
    norm_num at hi
  refine ⟨fun hi => hne (hi (by norm_num [design_apply])), optimal, ?_, hne⟩
  rw [penalty_eq, mem_minimizers_lassoSmooth_iff, lasso_minimizer_iff _ _ zero_lt_one,
    mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
  intro i
  fin_cases i <;> norm_num [design_apply, design_adjoint]

private theorem constant_eq :
    cyclicSweepConstant (Fin 2) (1 / 2) (‖design‖₊ ^ 2) = 2 + Real.sqrt 2 * 2 := by
  norm_num [cyclicSweepConstant, norm_design]

private theorem initial_gap : F 0 - F p = 1 / 2 := by
  rw [objective_eq, value, value]
  norm_num

theorem bounded_level_rate (k : ℕ) :
    let C := 2 + Real.sqrt 2 * 2
    P (cyclicCoordinate f blocks (1 / 2) order 0 k) - P p ≤
      max (1 / 2) (4 * (1 / 2) * C ^ 2 * 3 ^ 2) / (k + 1) := by
  have hr (z : Space) (hz : z ∈ compositeSublevel f (separableSum blocks) (F 0)) :
      infDist z S ≤ 3 := by
    have h := hz.2
    rw [objective_eq, value, value] at h
    norm_num at h
    have hl : |z 0| + |z 1| ≤ 2 := by linarith [sq_nonneg (z 0 + z 1 - 2)]
    have hn : ‖z‖ ≤ 2 := by
      apply le_of_sq_le_sq _ (by norm_num)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith only [pow_le_pow_left₀ (by positivity) hl 2,
        mul_nonneg (abs_nonneg (z 0)) (abs_nonneg (z 1))]
    have hp : ‖p‖ = 1 := by
      apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
    refine (infDist_le_dist_of_mem optimal).trans ?_
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith)
  have h := cyclicCoordinate_gap_le (g := blocks) order 0 (convexOn_lassoSmooth design 2)
    (differentiable_lassoSmooth design 2) (lipschitzWith_gradient_lassoSmooth design 2)
    (fun _ => isProperFunction_mul_abs 1) (fun _ => convex_realEpigraph_mul_abs zero_le_one)
    (fun _ => lowerSemicontinuous_mul_abs 1) (by norm_num) step_size optimal (feasible 0) hr k
  dsimp only at h
  rw [initial_gap, constant_eq, objective_eq] at h
  exact h

theorem rank_deficient_rate :
    let C := 2 + Real.sqrt 2 * 2
    ∃ α > 0, ∀ k : ℕ, P (cyclicCoordinate f blocks (1 / 2) order 0 k) - P p ≤
      (1 / (1 + α / (4 * (1 / 2) * C ^ 2))) ^ k * (1 / 2) := by
  intro C
  have hg := isProperFunction_separableSum (g := blocks) (fun _ => isProperFunction_mul_abs 1)
  have hpoly : IsPolyhedralFunction (separableSum blocks) := by
    rw [penalty_eq]
    exact isPolyhedralFunction_lassoPenalty _ zero_le_one
  have hs : StrongConvexOn univ 1 (halfSquaredDist (2 : ℝ)) :=
    isStronglyConvex_coe_iff.mp (isStronglyConvex_lassoLoss _)
  have hd : Differentiable ℝ (halfSquaredDist (2 : ℝ)) :=
    fun x => (hasGradientAt_halfSquaredDist _ x).differentiableAt
  obtain ⟨K, hK, hb⟩ := hpoly.exists_residual_errorBound (B := design) hg zero_lt_one hs hd optimal
  have hq := hpoly.compositeQuadraticGrowth (B := design) hg zero_lt_one hs hd optimal
    (optimal.2 (feasible 0)) hK hb
  have rate := HasCompositeQuadraticGrowth.cyclicCoordinate_gap_le (g := blocks) order 0
    (convexOn_lassoSmooth design 2) (differentiable_lassoSmooth design 2)
    (lipschitzWith_gradient_lassoSmooth design 2) (fun _ => isProperFunction_mul_abs 1)
    (fun _ => convex_realEpigraph_mul_abs zero_le_one) (fun _ => lowerSemicontinuous_mul_abs 1)
    (by norm_num) step_size hq (by positivity) ⟨feasible 0, le_rfl⟩
  refine ⟨2 / (K ^ 2 * (Real.sqrt (2 / 1) + Real.sqrt (F 0 - F p)) ^ 2), by positivity, ?_⟩
  intro k
  have h := rate k
  dsimp only at h
  rw [show halfSquaredDist 2 ∘ design = f from rfl, initial_gap, constant_eq, objective_eq] at h
  rw [initial_gap]
  exact h

#print axioms cyclicPrefix
#print axioms cyclicSweep
#print axioms cyclicSweepEnergy
#print axioms cyclicSweepConstant
#print axioms cyclicCoordinate
#print axioms cyclicPrefix_succ
#print axioms cyclicPrefix_apply
#print axioms cyclicSweep_apply
#print axioms cyclicSweepEnergy_eq
#print axioms norm_cyclicSweep_sub_prefix_le
#print axioms cyclicSweep_subgradient
#print axioms cyclicPrefix_mem
#print axioms cyclicSweep_descent
#print axioms cyclicSweep_le
#print axioms cyclicCoordinate_mem_sublevel
#print axioms cyclicSweep_gap_sq_le
#print axioms cyclicCoordinate_gap_le
#print axioms HasCompositeQuadraticGrowth.cyclicSweep_gap_le
#print axioms HasCompositeQuadraticGrowth.cyclicCoordinate_gap_le
#print axioms Space
#print axioms design
#print axioms blocks
#print axioms order
#print axioms latest_point
#print axioms missing_block
#print axioms zero_radius
#print axioms rank_deficient
#print axioms bounded_level_rate
#print axioms rank_deficient_rate

end Optimlib.Examples.CyclicCoordinate
