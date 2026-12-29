import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.Examples.FiniteSumMethods

local notation "E" => EuclideanSpace ℝ (Fin 2)

noncomputable def term (i : Fin 2) (x : E) : ℝ :=
  if i = 0 then x 0 ^ 2 + x 1 else x 1 ^ 2 - x 1

theorem objective (x : E) :
    uniformObjective term x = (x 0 ^ 2 + x 1 ^ 2) / 2 := by
  norm_num [uniformObjective, expect_eq_sum_div_card, Fin.sum_univ_two, term]

private theorem gradient_term (i : Fin 2) (x : E) :
    HasGradientAt (term i) (if i = 0 then !₂[2 * x 0, 1] else !₂[0, 2 * x 1 - 1]) x := by
  let u : E →L[ℝ] ℝ := EuclideanSpace.proj 0
  let v : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  rw [hasGradientAt_iff_hasFDerivAt]
  fin_cases i
  · convert ((u.hasFDerivAt (x := x)).pow 2).add v.hasFDerivAt using 1
    · rfl
    ext y
    simp [InnerProductSpace.toDual_apply_apply, u, v, EuclideanSpace.proj, PiLp.inner_apply,
      Fin.sum_univ_two]
    ring
  · convert ((v.hasFDerivAt (x := x)).pow 2).sub v.hasFDerivAt using 1
    · rfl
    ext y
    simp [InnerProductSpace.toDual_apply_apply, v, EuclideanSpace.proj, PiLp.inner_apply,
      Fin.sum_univ_two]
    ring

private theorem term_diff (i : Fin 2) : Differentiable ℝ (term i) :=
  fun x => (gradient_term i x).differentiableAt

private theorem term_convex (i : Fin 2) : ConvexOn ℝ Set.univ (term i) := by
  refine (convexOn_iff_gradient_support isOpen_univ convex_univ
    (term_diff i).differentiableOn).mpr fun x _ y _ => ?_
  rw [(gradient_term i x).gradient]
  fin_cases i <;> norm_num [term, PiLp.inner_apply, Fin.sum_univ_two] <;>
    nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private theorem term_lip (i : Fin 2) : LipschitzWith 2 (gradient (term i)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [(gradient_term i x).gradient, (gradient_term i y).gradient]
  have h := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) i) (two_pos (α := ℝ)).le
  fin_cases i <;>
    simpa [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq_eq_abs,
      sub_sub_sub_cancel_right, ← mul_sub, abs_mul] using h

theorem model : FiniteSumModel term 2 1 0 := by
  refine ⟨term_convex, term_diff, term_lip, one_pos, by norm_num, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    have h (x : E) : uniformObjective term x - 1 / 2 * ‖x‖ ^ 2 = 0 := by
      simp [objective, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs]
      ring
    simp_rw [h]
    exact convexOn_const _ convex_univ
  · intro x
    simp only [objective, PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

theorem full_gradient (x : E) : gradient (uniformObjective term) x = x := by
  rw [(hasGradientAt_uniformObjective (f := term) (x := x) (fun i => term_diff i x)).gradient]
  ext i
  fin_cases i <;> norm_num [uniformMean, Fin.sum_univ_two, (gradient_term _ _).gradient] <;> ring

private theorem four_histories (G : (Fin 2 → Fin 2) → ℝ) :
    (𝔼 ω, G ω) = (G ![0, 0] + G ![0, 1] + (G ![1, 0] + G ![1, 1])) / 4 := by
  rw [expect_eq_sum_div_card, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp G,
    Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_two]

local notation "P" => (!₂[1, 1] : E)
local notation "Q" => (!₂[15 / 16, 15 / 16] : E)
local notation "η" => (1 / 16 : ℝ)
local notation "G" => (fun i => gradient (term i))
local notation "Z" => (fun _ : Fin 2 => fun _ : ℝ => (0 : EReal))

theorem full_step : gradientDescent (uniformObjective term) η P 1 = Q := by
  rw [gradientDescent_succ, gradientDescent_zero, full_gradient]
  ext i
  fin_cases i <;> norm_num

private theorem mean_start : uniformMean (fun j => gradient (term j) P) = P :=
  (hasGradientAt_uniformObjective (f := term) (x := P) (fun i => term_diff i P)).gradient.symm.trans
    (full_gradient _)

theorem coordinate_step (x : E) (i j : Fin 2) :
    blockCoordinateStep (uniformObjective term) Z η x i j =
      if j = i then 15 / 16 * x j else x j := by
  rw [blockCoordinateStep_zero _ (by norm_num), full_gradient]
  by_cases h : j = i
  · subst j
    simp
    ring
  · simp [h]

theorem coordinate_first :
    blockCoordinateStep (uniformObjective term) Z η P 0 = !₂[15 / 16, 1] ∧
    blockCoordinateStep (uniformObjective term) Z η P 1 = !₂[1, 15 / 16] := by
  constructor <;> ext i <;> rw [coordinate_step] <;> fin_cases i <;> norm_num

private noncomputable def outcome (i : Fin 2) : E :=
  if i = 0 then !₂[113 / 128, 7 / 8] else !₂[7 / 8, 113 / 128]

theorem saga_first (i : Fin 2) : SAGA.step G η (SAGA.init G P) i =
    { SAGA.init G P with x := Q } := by
  have h : P - η • P = Q := by ext j; fin_cases j <;> norm_num
  have hx := SAGA.step_init_x G η P i
  rw [mean_start, h] at hx
  rw [← hx]
  simp [SAGA.step, SAGA.init]

private theorem second_update (i : Fin 2) :
    Q - η • (gradient (term i) Q - gradient (term i) P + P) = outcome i := by
  rw [(gradient_term _ _).gradient, (gradient_term _ _).gradient]
  ext j
  fin_cases i <;> fin_cases j <;> norm_num [outcome]

private theorem saga_two (ω : Fin 2 → Fin 2) :
    (SAGA.run G η P ω 2).x = outcome (ω 1) := by
  have h₁ := SAGA.run_succ G η P ω (1 : Fin 2)
  have h₀ := SAGA.run_succ G η P ω (0 : Fin 2)
  norm_num only [Fin.val_one, Fin.val_zero] at h₀ h₁
  rw [h₁, h₀, SAGA.run_zero, saga_first, SAGA.step_x]
  simp only [SAGA.estimator, SAGA.init, mean_start]
  exact second_update _

theorem svrg_first (i : Fin 2) : svrgStep term η P P i = Q := by
  rw [svrgStep_self, mean_start]
  ext j
  fin_cases j <;> norm_num

private theorem svrg_two (ω : Fin 2 → Fin 2) :
    svrgInner term η P ω 2 = outcome (ω 1) := by
  have h₁ := svrgInner_succ term η P ω (1 : Fin 2)
  have h₀ := svrgInner_succ term η P ω (0 : Fin 2)
  norm_num only [Fin.val_one, Fin.val_zero] at h₀ h₁
  rw [h₁, h₀, svrgInner_zero, svrg_first]
  have h : uniformMean (componentGradients term P) = P := mean_start
  rw [svrgStep, controlVariate, h]
  exact second_update _

theorem snapshot_two (ω : Fin 2 → Fin 2) :
    svrgSnapshot term η P ω = !₂[31 / 32, 31 / 32] := by
  have h₀ := svrgInner_succ term η P ω (0 : Fin 2)
  norm_num only [Fin.val_zero] at h₀
  ext j
  fin_cases j <;> norm_num [svrgSnapshot, uniformMean, Fin.sum_univ_two, h₀, svrg_first]

theorem component_average :
    (𝔼 ω : Fin 2 → Fin 2, uniformObjective term (svrgInner term η P ω 2)) = 25313 / 32768 ∧
    (𝔼 ω : Fin 2 → Fin 2, uniformObjective term (SAGA.run G η P ω 2).x) = 25313 / 32768 ∧
    (𝔼 ω : Fin 2 → Fin 2, uniformObjective term (svrgSnapshot term η P ω)) = 961 / 1024 := by
  simp only [four_histories, svrg_two, saga_two, snapshot_two, objective]
  norm_num [outcome]

private theorem coordinate_two (ω : Fin 2 → Fin 2) :
    randomizedCoordinate (uniformObjective term) Z η P ω 2 =
      blockCoordinateStep (uniformObjective term) Z η
        (blockCoordinateStep (uniformObjective term) Z η P (ω 0)) (ω 1) := by
  have h := randomizedCoordinate_succ (uniformObjective term) Z η P ω
  have h₀ := h 0
  have h₁ := h 1
  norm_num only [Fin.val_one, Fin.val_zero] at h₀ h₁
  rw [h₁, h₀, randomizedCoordinate_zero]

theorem coordinate_average :
    (𝔼 ω : Fin 2 → Fin 2, uniformObjective term
      (randomizedCoordinate (uniformObjective term) Z η P ω 2)) = 231361 / 262144 := by
  simp only [four_histories, coordinate_two, objective, coordinate_step]
  norm_num

theorem factors :
    svrgRate 2 1 η 64 = 2 / 3 ∧ SAGA.factor 1 η (Fintype.card (Fin 2)) = 15 / 16 := by
  norm_num [svrgRate, SAGA.factor]

theorem saga_rate (N : ℕ) :
    (𝔼 ω : Fin N → Fin 2, finiteSumError term 0 (SAGA.run G η P ω N).x) ≤
      (15 / 16) ^ N * (17 / 8) := by
  have h := SAGA.expected_error model (by norm_num : 0 < η) (by norm_num) P N
  refine h.trans_eq ?_
  rw [factors.2, SAGA.potential_init]
  norm_num [gradientError, tableError, componentGradients, (gradient_term _ _).gradient,
    expect_eq_sum_div_card, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs]

theorem svrg_rate (K : ℕ) :
    (𝔼 ω : Fin K → Fin 64 → Fin 2, finiteSumError term 0 (svrgOrbit term η P ω K)) ≤
      (2 / 3) ^ K := by
  have h := model.svrgOrbit_le_two_thirds (m := 64) (by norm_num) P K
  norm_num [finiteSumError, objective] at h ⊢
  exact h

#print axioms term
#print axioms objective
#print axioms model
#print axioms full_gradient
#print axioms full_step
#print axioms coordinate_step
#print axioms coordinate_first
#print axioms saga_first
#print axioms svrg_first
#print axioms snapshot_two
#print axioms component_average
#print axioms coordinate_average
#print axioms factors
#print axioms saga_rate
#print axioms svrg_rate

end Optimlib.Examples.FiniteSumMethods
