import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal

namespace Optimlib.Examples.SVRG

noncomputable def components (i : Bool) (x : ℝ) : ℝ := if i then x ^ 2 else 0

theorem component_gradient (i : Bool) (x : ℝ) :
    gradient (components i) x = if i then 2 * x else 0 := by
  rw [gradient_eq_deriv']
  cases i
  · exact (hasDerivAt_const x (0 : ℝ)).deriv
  · change deriv (fun y : ℝ => y ^ 2) x = 2 * x
    norm_num [(hasDerivAt_pow 2 x).deriv]

theorem objective (x : ℝ) : uniformObjective components x = x ^ 2 / 2 := by
  norm_num [uniformObjective, expect_eq_sum_div_card, Fintype.sum_bool, components]

theorem model : FiniteSumModel components 2 1 0 := by
  refine ⟨?_, ?_, ?_, by norm_num, by norm_num, ?_, ?_⟩
  · rintro (_ | _)
    · exact convexOn_const _ convex_univ
    · exact even_two.convexOn_pow
  · rintro (_ | _) x
    · exact (hasDerivAt_const x (0 : ℝ)).differentiableAt
    · exact (hasDerivAt_pow 2 x).differentiableAt
  · intro i
    refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
    rw [component_gradient, component_gradient]
    cases i <;> norm_num [Real.norm_eq_abs, ← mul_sub, abs_mul]
  · rw [strongConvexOn_iff_convex]
    refine (convexOn_const (0 : ℝ) convex_univ).congr fun x _ => ?_
    rw [objective, Real.norm_eq_abs, sq_abs]
    ring
  · intro x
    rw [objective, objective]
    norm_num
    positivity

theorem step (s x η : ℝ) (i : Bool) :
    svrgStep components η s x i = x - η * (if i then 2 * x - s else s) := by
  cases i <;> norm_num [svrgStep, controlVariate, componentGradients, component_gradient,
    uniformMean, Fintype.sum_bool] <;> left <;> ring

theorem optimum_not_absorbing :
    finiteSumError components 0 0 = 0 ∧ svrgStep components (1 / 16) 1 0 true = 1 / 16 ∧
    svrgStep components (1 / 16) 1 0 false = -1 / 16 := by
  norm_num [finiteSumError, step]

theorem singleton_inner (x s η : ℝ) :
    svrgStep (fun _ : Unit => components true) η s x () = x - η * (2 * x) := by
  rw [svrgStep_singleton _ _ _ (by simp), gradientDescent_succ, gradientDescent_zero,
    component_gradient, smul_eq_mul, ite_eq_left rfl]

theorem one_input_not_last (ω : Fin 1 → Bool) :
    svrgSnapshot components (1 / 16) 1 ω = 1 ∧ svrgInner components (1 / 16) 1 ω 1 = 15 / 16 := by
  refine ⟨svrgSnapshot_one _ _ _ _, ?_⟩
  rw [svrgInner_succ _ _ _ _ (⟨0, by decide⟩ : Fin 1)]
  norm_num [step]

theorem no_strict_contraction (ρ : ℝ) (hρ : ρ < 1) (K : ℕ) :
    ρ * finiteSumError components 0 1 < 𝔼 ω : Fin K → Fin 1 → Bool,
      finiteSumError components 0 (svrgOrbit components (1 / 16) 1 ω K) := by
  simp only [svrgOrbit_one _ _ _ _ (le_refl K), Fintype.expect_const]
  norm_num [finiteSumError, objective]
  linarith

theorem three_inputs (ω : Fin 3 → Bool) :
    svrgSnapshot components (1 / 8) 1 ω = if ω 1 then 85 / 96 else 7 / 8 := by
  rw [svrgSnapshot_eq, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero,
    svrgInner_succ _ _ _ _ (⟨1, by decide⟩ : Fin 3),
    svrgInner_succ _ _ _ _ (⟨0, by decide⟩ : Fin 3)]
  norm_num [step, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl]
  split <;> norm_num

theorem historical_snapshot :
    let S := fun ω : Fin 2 → Fin 3 → Bool => svrgOrbit components (1 / 8) 1 ω 1
    PrefixAdapted 1 S ∧ ¬ PrefixAdapted 0 S := by
  intro S
  refine ⟨svrgOrbit_adapted _ _ _ (by decide), fun h => ?_⟩
  have he := h (fun _ _ => false) (fun _ _ => true) (fun _ hj => by omega)
  unfold S at he
  rw [svrgOrbit_succ _ _ _ _ (⟨0, by decide⟩ : Fin 2),
    svrgOrbit_succ _ _ _ _ (⟨0, by decide⟩ : Fin 2)] at he
  norm_num [three_inputs] at he

theorem rate_constant : svrgRate 2 1 (1 / 16) 64 = 2 / 3 := by norm_num [svrgRate]

theorem historical_conditional (ω : Fin 2 → Fin 64 → Bool) :
    resampleMean 1 (fun ξ => finiteSumError components 0 (svrgOrbit components (1 / 16) 1 ξ 2)) ω ≤
      2 / 3 * finiteSumError components 0 (svrgOrbit components (1 / 16) 1 ω 1) := by
  have h := model.svrgOrbit_conditional (η := 1 / 16) (by norm_num) (by norm_num)
    (by decide : 0 < 64) 1 1 ω
  rw [NNReal.coe_ofNat, rate_constant] at h
  exact h

theorem geometric (K : ℕ) :
    (𝔼 ω : Fin K → Fin 64 → Bool, finiteSumError components 0
      (svrgOrbit components (1 / 16) 1 ω K)) ≤ (2 / 3 : ℝ) ^ K * (1 / 2) := by
  have h := model.svrgOrbit_le_two_thirds (m := 64) (by norm_num) 1 K
  norm_num [finiteSumError, objective] at h ⊢
  exact h

theorem query_count (ω : Fin 2 → Fin 64 → Bool) :
    svrgCountedRun components (1 / 16) 1 ω 2 = (svrgOrbit components (1 / 16) 1 ω 2, 260) := by
  rw [svrgCountedRun_eq _ _ _ _ le_rfl]
  norm_num

theorem optimal_epoch_count (ε : ℝ) :
    svrgEpochCount (svrgRate 2 1 (1 / 16) 64) (finiteSumError components 0 0) ε = 0 := by
  simp [svrgEpochCount, finiteSumError]

theorem accuracy {ε : ℝ} (hε : 0 < ε) :
    let K := ⌈Real.log (ε / (1 / 2)) / Real.log (2 / 3)⌉₊
    (𝔼 ω : Fin K → Fin 64 → Bool,
      finiteSumError components 0 (svrgCountedRun components (1 / 16) 1 ω K).1) ≤ ε ∧
    ∀ ω : Fin K → Fin 64 → Bool, (svrgCountedRun components (1 / 16) 1 ω K).2 ≤ K * 130 := by
  have hc := model.svrgComplexity (η := 1 / 16) (by norm_num) (by norm_num)
    (by decide : 0 < 64) (by norm_num [svrgRate]) 1 hε
  rw [NNReal.coe_ofNat, rate_constant,
    show finiteSumError components 0 1 = 1 / 2 by norm_num [finiteSumError, objective]] at hc
  norm_num [svrgEpochCount] at hc ⊢
  exact hc

end Optimlib.Examples.SVRG

#print axioms Optimlib.svrgFold
#print axioms Optimlib.svrgStep
#print axioms Optimlib.svrgStep_self
#print axioms Optimlib.svrgStep_singleton
#print axioms Optimlib.svrgInner
#print axioms Optimlib.svrgInner_zero
#print axioms Optimlib.svrgInner_succ
#print axioms Optimlib.svrgInner_adapted
#print axioms Optimlib.svrgSnapshot
#print axioms Optimlib.svrgSnapshot_eq
#print axioms Optimlib.svrgSnapshot_one
#print axioms Optimlib.svrgOrbit
#print axioms Optimlib.svrgOrbit_zero
#print axioms Optimlib.svrgOrbit_succ
#print axioms Optimlib.svrgOrbit_adapted
#print axioms Optimlib.svrgOrbit_one
#print axioms Optimlib.svrgQuery
#print axioms Optimlib.svrgCountedInner
#print axioms Optimlib.svrgCountedInner_eq
#print axioms Optimlib.svrgCountedRun
#print axioms Optimlib.svrgCountedRun_eq
#print axioms Optimlib.svrgRate
#print axioms Optimlib.svrgRate_pos
#print axioms Optimlib.svrgRate_le_two_thirds
#print axioms Optimlib.svrgEpochCount
#print axioms Optimlib.FiniteSumModel.svrgStep_le
#print axioms Optimlib.FiniteSumModel.svrgInner_conditional
#print axioms Optimlib.FiniteSumModel.svrgSnapshot_le
#print axioms Optimlib.FiniteSumModel.svrgOrbit_conditional
#print axioms Optimlib.FiniteSumModel.svrgOrbit_le
#print axioms Optimlib.FiniteSumModel.svrgOrbit_le_two_thirds
#print axioms Optimlib.FiniteSumModel.svrgOrbit_le_epsilon
#print axioms Optimlib.FiniteSumModel.svrgComplexity
#print axioms Optimlib.Examples.SVRG.components
#print axioms Optimlib.Examples.SVRG.component_gradient
#print axioms Optimlib.Examples.SVRG.objective
#print axioms Optimlib.Examples.SVRG.model
#print axioms Optimlib.Examples.SVRG.step
#print axioms Optimlib.Examples.SVRG.optimum_not_absorbing
#print axioms Optimlib.Examples.SVRG.singleton_inner
#print axioms Optimlib.Examples.SVRG.one_input_not_last
#print axioms Optimlib.Examples.SVRG.no_strict_contraction
#print axioms Optimlib.Examples.SVRG.three_inputs
#print axioms Optimlib.Examples.SVRG.historical_snapshot
#print axioms Optimlib.Examples.SVRG.rate_constant
#print axioms Optimlib.Examples.SVRG.historical_conditional
#print axioms Optimlib.Examples.SVRG.geometric
#print axioms Optimlib.Examples.SVRG.query_count
#print axioms Optimlib.Examples.SVRG.optimal_epoch_count
#print axioms Optimlib.Examples.SVRG.accuracy
