import Optimlib

open Finset Optimlib
open scoped BigOperators RealInnerProductSpace

namespace OptimlibTest.RandomizedCoordinate

local notation "H" => EuclideanSpace ℝ (Fin 2)
local notation "B" => (PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0 : H →L[ℝ] ℝ)
local notation "F" => lassoSmooth B 0
local notation "Z" => (fun _ : Fin 2 => fun _ : ℝ => (0 : EReal))
local notation "P" => (!₂[1, 0] : H)
local notation "X" => randomizedCoordinate F Z 1 P

private theorem penalty_zero : separableSum Z = fun _ => 0 := by
  funext x
  simp [separableSum]

private theorem first_gradient (x : H) : gradient F x = EuclideanSpace.single 0 (x 0) := by
  rw [(hasGradientAt_lassoSmooth B 0 x).gradient, sub_zero]
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_single_left]
  simp [mul_comm]

private theorem first_value (x : H) : F x = (x 0) ^ 2 / 2 := by
  simp [lassoSmooth, Real.norm_eq_abs]

private theorem step_zero (x : H) : blockCoordinateStep F Z 1 x 0 = blockReplace x 0 0 := by
  rw [blockCoordinateStep_zero F zero_lt_one, first_gradient]
  simp

private theorem step_one (x : H) : blockCoordinateStep F Z 1 x 1 = x := by
  rw [blockCoordinateStep_zero F zero_lt_one, first_gradient]
  simp [blockReplace]

theorem two_draws :
    X ![0, 0] 2 = 0 ∧ X ![0, 1] 2 = 0 ∧ X ![1, 0] 2 = 0 ∧ X ![1, 1] 2 = P := by
  have hz : blockReplace P 0 0 = 0 := by
    ext i
    fin_cases i <;> norm_num
  have h0 : blockReplace (0 : H) 0 0 = 0 := by simp [blockReplace]
  norm_num [randomizedCoordinate, step_zero, step_one, hz, h0]

theorem repeated_weight (V : H → ℝ) :
    (𝔼 ω : Fin 2 → Fin 2, V (X ω 2)) = (3 * V 0 + V P) / 4 := by
  let G := fun ω : Fin 2 → Fin 2 => V (X ω 2)
  have h : (𝔼 ω, G ω) = (G ![0, 0] + G ![0, 1] + (G ![1, 0] + G ![1, 1])) / 4 := by
    rw [expect_eq_sum_div_card, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp G,
      Fintype.sum_prod_type]
    norm_num [Fin.sum_univ_two]
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := two_draws
  refine h.trans ?_
  simp only [G, h₀₀, h₀₁, h₁₀, h₁₁]
  ring

theorem mean_two_draws : (𝔼 ω : Fin 2 → Fin 2, F (X ω 2)) = 1 / 8 := by
  rw [repeated_weight]
  norm_num [first_value]

theorem conditional_second_draw :
    resampleMean 1 (fun ω : Fin 2 → Fin 2 => F (X ω 2)) ![1, 0] = 1 / 4 ∧
      resampleMean 1 (fun ω : Fin 2 → Fin 2 => F (X ω 2)) ![0, 0] = 0 := by
  have h (ω : Fin 2 → Fin 2) : resampleMean 1 (fun η => F (X η 2)) ω =
      𝔼 a, F (blockCoordinateStep F Z 1 (X ω 1) a) :=
    resampleMean_randomizedCoordinate F Z 1 P (1 : Fin 2) ω F
  rw [h, h]
  norm_num [expect_eq_sum_div_card, Fin.sum_univ_two, randomizedCoordinate, step_one,
    step_zero, first_value]

theorem not_pathwise :
    X ![1, 1] 1 = P ∧ (1 / 2 : ℝ) * F P < F (X ![1, 1] 1) := by
  have h : X ![1, 1] 1 = P := by norm_num [randomizedCoordinate, step_one]
  exact ⟨h, by rw [h]; norm_num [first_value]⟩

theorem first_draw_needed :
    PrefixAdapted 1 (fun ω : Fin 2 → Fin 2 => X ω 1) ∧
      ¬ PrefixAdapted 0 (fun ω : Fin 2 → Fin 2 => X ω 1) := by
  refine ⟨randomizedCoordinate_prefixAdapted F Z 1 P (1 : Fin 2), fun h => ?_⟩
  have he := h ![0, 0] ![1, 1] (by intros; omega)
  have he' := congrArg (fun x : H => x 0) he
  norm_num [randomizedCoordinate, step_zero, step_one] at he'

private theorem hLt : ((‖B‖₊ ^ 2 : NNReal) : ℝ) * 1 ≤ 1 := by
  have hB : ‖B‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound B zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x 0
  simpa using pow_le_pow_left₀ (norm_nonneg B) hB 2

private theorem hj : P ∈ compositeSublevel F (separableSum Z) (1 / 2) := by
  rw [penalty_zero]
  constructor <;> norm_num [mem_effectiveDomain, compositeValue, first_value]

theorem quadratic_PL : HasProximalPLOn F (separableSum Z) 1 0 1
    (compositeSublevel F (separableSum Z) (1 / 2)) := by
  rw [penalty_zero]
  intro x _ _
  rw [proximalModelDecrease_zero zero_lt_one, first_gradient, EuclideanSpace.single,
    PiLp.norm_single]
  simp [compositeValue, first_value, Real.norm_eq_abs]
  linarith

theorem geometric (N : ℕ) :
    (𝔼 ω : Fin N → Fin 2, F (X ω N)) ≤ (1 / 2 : ℝ) ^ N * (1 / 2) := by
  have h := quadratic_PL.randomizedCoordinate_gap_le (differentiable_lassoSmooth B 0)
    (lipschitzWith_gradient_lassoSmooth B 0) (fun _ => isProperFunction_zero ℝ)
    (fun _ => convex_realEpigraph_zero ℝ) (fun _ => lowerSemicontinuous_const)
    zero_lt_one hLt (by norm_num) hj N
  norm_num [penalty_zero, compositeValue, first_value] at h ⊢
  exact h

theorem sublinear {N : ℕ} (hN : 0 < N) : (𝔼 ω : Fin N → Fin 2, F (X ω N)) ≤ 2 / (N : ℝ) := by
  have hp : (0 : H) ∈ minimizers (compositeValue F (separableSum Z))
      (effectiveDomain (separableSum Z)) := by
    rw [penalty_zero]
    refine ⟨by simp [mem_effectiveDomain], fun x _ => ?_⟩
    simp only [compositeValue, first_value, PiLp.zero_apply, EReal.toReal_zero, add_zero]
    norm_num
    positivity
  have h := randomizedCoordinate_gap_le (differentiable_lassoSmooth B 0)
    (lipschitzWith_gradient_lassoSmooth B 0) (fun _ => isProperFunction_zero ℝ)
    (fun _ => convex_realEpigraph_zero ℝ) (fun _ => lowerSemicontinuous_const)
    zero_lt_one hLt (convexOn_lassoSmooth B 0) hj.1 hp hN
  have hP : ‖P‖ ^ 2 = 1 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  norm_num [penalty_zero, compositeValue, first_value, hP] at h ⊢
  exact h

theorem rank_deficient_lasso :
    let G := lassoObjective B 0 1
    ∃ p, IsMinOn G Set.univ p ∧ ∃ α > 0, ∀ N : ℕ,
      (𝔼 ω : Fin N → Fin 2, (G (randomizedCoordinate F (fun _ z => ↑(1 * |z|)) 1 P ω N) - G p)) ≤
        (1 - min 1 (α / 2) / 4) ^ N * (G P - G p) := by
  have h := lasso_randomizedCoordinate_gap_le B 0 zero_lt_one zero_lt_one (by simpa using hLt) P
  norm_num at h ⊢
  exact h

#print axioms Optimlib.randomizedCoordinate
#print axioms Optimlib.randomizedCoordinate_zero
#print axioms Optimlib.randomizedCoordinate_succ
#print axioms Optimlib.randomizedCoordinate_prefixAdapted
#print axioms Optimlib.resampleMean_randomizedCoordinate
#print axioms Optimlib.randomizedCoordinate_mem
#print axioms Optimlib.randomizedCoordinate_antitone
#print axioms Optimlib.randomizedCoordinate_mem_compositeSublevel
#print axioms Optimlib.randomizedCoordinate_conditional_le
#print axioms Optimlib.HasProximalPLOn.randomizedCoordinate_conditional_le
#print axioms Optimlib.randomizedCoordinate_gap_le
#print axioms Optimlib.HasProximalPLOn.randomizedCoordinate_gap_le
#print axioms Optimlib.lasso_randomizedCoordinate_gap_le
#print axioms two_draws
#print axioms repeated_weight
#print axioms mean_two_draws
#print axioms conditional_second_draw
#print axioms not_pathwise
#print axioms first_draw_needed
#print axioms quadratic_PL
#print axioms geometric
#print axioms sublinear
#print axioms rank_deficient_lasso

end OptimlibTest.RandomizedCoordinate
