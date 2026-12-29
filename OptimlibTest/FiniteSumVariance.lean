import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal

namespace Optimlib.Examples.FiniteSumVariance

section Tables

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

theorem constant_table [Nonempty ι] (f : ι → H → ℝ) (x c : H) (i : ι) :
    controlVariate f x (fun _ => c) i = gradient (f i) x := by
  rw [controlVariate, uniformMean_const, sub_add_cancel]

theorem optimal_table {f : ι → H → ℝ} {L : ℝ≥0} {μ : ℝ} {p : H}
    (h : FiniteSumModel f L μ p) (x : H) :
    tableError f p (componentGradients f p) = 0 ∧
    (∀ i, controlVariate f x (componentGradients f p) i = gradient (f i) x - gradient (f i) p) ∧
    (𝔼 i, ‖controlVariate f x (componentGradients f p) i‖ ^ 2) = gradientError f p x := by
  have he := (h.gradient_eq p).symm.trans h.gradient_min
  refine ⟨?_, ?_, ?_⟩
  · simp [tableError, componentGradients]
  · intro i
    rw [controlVariate, he, add_zero]
    rfl
  · simp only [controlVariate, he, add_zero]
    rfl

end Tables

noncomputable def components (i : Bool) (x : ℝ) : ℝ := if i then x else x ^ 2 - x

theorem component_gradient (i : Bool) (x : ℝ) :
    gradient (components i) x = if i then 1 else 2 * x - 1 := by
  rw [gradient_eq_deriv']
  cases i
  · change deriv (fun y : ℝ => y ^ 2 - y) x = 2 * x - 1
    norm_num [((hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)).deriv]
  · exact (hasDerivAt_id' x).deriv

theorem objective (x : ℝ) : uniformObjective components x = x ^ 2 / 2 := by
  norm_num [uniformObjective, expect_eq_sum_div_card, Fintype.sum_bool, components]

theorem model : FiniteSumModel components 2 1 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rintro (_ | _)
    · exact (Even.convexOn_pow even_two).sub (concaveOn_id convex_univ)
    · exact convexOn_id convex_univ
  · rintro (_ | _) x
    · exact ((hasDerivAt_pow 2 x).fun_sub (hasDerivAt_id' x)).differentiableAt
    · exact (hasDerivAt_id' x).differentiableAt
  · intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [component_gradient, component_gradient]
    cases i
    · norm_num [Real.norm_eq_abs, ← mul_sub, abs_mul]
    · norm_num
  · rw [strongConvexOn_iff_convex]
    refine (convexOn_const (0 : ℝ) convex_univ).congr fun x _ => ?_
    rw [objective, Real.norm_eq_abs, sq_abs]
    ring
  · intro x
    rw [objective, objective]
    norm_num
    positivity

theorem opposite_gradients :
    gradient (components true) 0 = 1 ∧ gradient (components false) 0 = -1 ∧
      gradient (uniformObjective components) 0 = 0 := by
  refine ⟨?_, ?_, model.gradient_min⟩ <;> norm_num [component_gradient]

theorem tight_gradient_error (x : ℝ) :
    gradientError components 0 x = 2 * (2 : ℝ) * finiteSumError components 0 x := by
  norm_num [gradientError, tableError, componentGradients, component_gradient,
    expect_eq_sum_div_card, Fintype.sum_bool, Real.norm_eq_abs, sq_abs, finiteSumError, objective]
  ring

theorem prefix_estimator (ω : Fin 2 → Bool) :
    let X := fun η : Fin 2 → Bool => if η 0 then (1 : ℝ) else 0
    let A := fun η : Fin 2 → Bool => componentGradients components (X η)
    let v := fun η => controlVariate components (X η) (A η) (η 1)
    resampleMean 1 v ω = gradient (uniformObjective components) (X ω) ∧
      resampleMean 1 (fun η => ‖v η‖ ^ 2) ω ≤
        2 * gradientError components 0 (X ω) + 2 * tableError components 0 (A ω) := by
  intro X A v
  have hx : PrefixAdapted (1 : Fin 2).val X := by
    intro η ξ he
    simp only [X, he 0 (by decide)]
  have ha : PrefixAdapted (1 : Fin 2).val A := fun η ξ he =>
    congrArg (componentGradients components) (hx η ξ he)
  exact ⟨model.resampleMean_controlVariate hx ha ω, model.resampleMean_controlVariate_sq_le hx ha ω⟩

theorem overwrite_bias :
    let a := fun _ : Bool => (1 : ℝ)
    let overwrite := fun i => Function.update a i (gradient (components i) 0)
    uniformMean (controlVariate components 0 a) = 0 ∧
      uniformMean (fun i => controlVariate components 0 (overwrite i) i) = 1 / 2 := by
  intro a overwrite
  refine ⟨(model.mean_controlVariate 0 a).trans model.gradient_min, ?_⟩
  norm_num [controlVariate, overwrite, a, component_gradient, uniformMean_real,
    expect_eq_sum_div_card, Fintype.sum_bool, Function.update_apply]

#print axioms FiniteSumModel
#print axioms componentGradients
#print axioms finiteSumError
#print axioms tableError
#print axioms gradientError
#print axioms controlVariate
#print axioms FiniteSumModel.L_pos
#print axioms FiniteSumModel.objective_diff
#print axioms FiniteSumModel.gradient_eq
#print axioms FiniteSumModel.gradient_min
#print axioms FiniteSumModel.error_nonneg
#print axioms FiniteSumModel.growth
#print axioms FiniteSumModel.inner_lower
#print axioms FiniteSumModel.gradientError_le
#print axioms FiniteSumModel.objective_convex
#print axioms FiniteSumModel.objective_lip
#print axioms FiniteSumModel.error_le
#print axioms FiniteSumModel.mean_controlVariate
#print axioms FiniteSumModel.expect_controlVariate_sq_le
#print axioms FiniteSumModel.resampleMean_controlVariate
#print axioms FiniteSumModel.resampleMean_controlVariate_sq_le
#print axioms constant_table
#print axioms optimal_table
#print axioms components
#print axioms component_gradient
#print axioms objective
#print axioms model
#print axioms opposite_gradients
#print axioms tight_gradient_error
#print axioms prefix_estimator
#print axioms overwrite_bias

end Optimlib.Examples.FiniteSumVariance
