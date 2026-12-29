/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.GeometricProgram

open Real Set

private def power (c a : ℝ) (hc : 0 < c) : Monomial Unit := ⟨c, hc, fun _ => a⟩

private def identityTerm := power 1 1 zero_lt_one

private def identityCost : Posynomial Unit := Posynomial.mk Unit fun _ => identityTerm

private def pair (m n : Monomial Unit) : Posynomial Unit :=
  Posynomial.mk Bool fun b => if b then m else n

private theorem pair_eval (m n : Monomial Unit) (x : Unit → ℝ) :
    (pair m n).eval x = m.eval x + n.eval x :=
  Fintype.sum_bool fun b => (if b then m else n).eval x

private theorem pair_logEval (m n : Monomial Unit) (y : Unit → ℝ) :
    (pair m n).logEval y = log (exp (m.logAffine y) + exp (n.logAffine y)) :=
  congrArg log (Fintype.sum_bool fun b => exp ((if b then m else n).logAffine y))

private def reciprocalSum : GeometricProgram Unit Empty Empty where
  objective := pair identityTerm (power 1 (-1) zero_lt_one)
  ineq := Empty.elim
  eqn := Empty.elim

private theorem reciprocalSum_eval (x : Unit → ℝ) :
    reciprocalSum.objective.eval x = x () + (x ())⁻¹ := by
  simp [reciprocalSum, pair_eval, identityTerm, power, Monomial.eval, rpow_neg_one]

/-- `x + 1/x` is minimized at `1`, hence the log problem is minimized at `0`. -/
theorem reciprocalSum_minimum :
    1 ∈ minimizers reciprocalSum.objective.eval reciprocalSum.feasible ∧
    0 ∈ minimizers reciprocalSum.objective.logEval reciprocalSum.logFeasible ∧
    optimalValue reciprocalSum.objective.eval reciprocalSum.feasible = (↑(2 : ℝ) : EReal) ∧
    optimalValue reciprocalSum.objective.logEval reciprocalSum.logFeasible = (log 2 : EReal) := by
  have h1 : reciprocalSum.objective.eval 1 = 2 := by norm_num [reciprocalSum_eval]
  have hm : 1 ∈ minimizers reciprocalSum.objective.eval reciprocalSum.feasible := by
    refine ⟨by simp [Optimlib.GeometricProgram.feasible], isMinOn_iff.mpr fun x hx => ?_⟩
    rw [h1, reciprocalSum_eval]
    have h := hx.1 ()
    apply le_of_mul_le_mul_right _ h
    rw [add_mul, inv_mul_cancel₀ h.ne']
    nlinarith [sq_nonneg (x () - 1)]
  have hv := (mem_minimizers_iff_optimalValue.mp hm).2
  rw [h1] at hv
  refine ⟨hm, ?_, hv, reciprocalSum.optimalValue_log_of_pos (by norm_num) hv⟩
  rw [reciprocalSum.mem_logMinimizers_iff, show exp ∘ (0 : Unit → ℝ) = 1 by ext; simp]
  exact hm

private def identityProblem : GeometricProgram Unit Empty Empty :=
  ⟨identityCost, Empty.elim, Empty.elim⟩

private theorem identityCost_eval (x : Unit → ℝ) : identityCost.eval x = x () := by
  change (∑ _ : Unit, identityTerm.eval x) = _
  simp [identityTerm, power, Monomial.eval]

/-- Positive feasible objectives can approach zero without attaining it. -/
theorem identity_no_minimum :
    optimalValue identityCost.eval identityProblem.feasible = 0 ∧
    optimalValue identityCost.logEval identityProblem.logFeasible = ⊥ ∧
    minimizers identityCost.eval identityProblem.feasible = ∅ ∧
    minimizers identityCost.logEval identityProblem.logFeasible = ∅ := by
  have hv : optimalValue identityCost.eval identityProblem.feasible = 0 := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun _ hx =>
      EReal.coe_nonneg.mpr (identityCost.eval_pos hx.1).le)
    by_contra! ht
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real ht
    have hx : (fun _ => r) ∈ identityProblem.feasible := by
      simp [Optimlib.GeometricProgram.feasible, EReal.coe_pos.mp hr]
    exact hr'.not_ge (by simpa only [identityCost_eval] using optimalValue_le identityCost.eval hx)
  have hlog := identityProblem.optimalValue_log_of_zero hv
  refine ⟨hv, hlog, eq_empty_of_forall_notMem fun x hx => ?_,
    eq_empty_of_forall_notMem fun y hy => ?_⟩
  · exact (EReal.coe_pos.mpr (identityCost.eval_pos hx.1.1)).ne
      (hv.symm.trans (mem_minimizers_iff_optimalValue.mp hx).2)
  · exact EReal.coe_ne_bot _ ((mem_minimizers_iff_optimalValue.mp hy).2.symm.trans hlog)

private def shifted : GeometricProgram Unit Empty Empty where
  objective := pair identityTerm (power 1 0 zero_lt_one)
  ineq := Empty.elim
  eqn := Empty.elim

/-- A positive infimum also need not be attained: `x + 1` tends to `1`. -/
theorem shifted_unattained :
    optimalValue shifted.objective.eval shifted.feasible = 1 ∧
    optimalValue shifted.objective.logEval shifted.logFeasible = 0 ∧
    minimizers shifted.objective.eval shifted.feasible = ∅ := by
  have he : shifted.objective.eval = fun x => 1 * identityCost.eval x + 1 := by
    funext x
    simp [shifted, pair_eval, identityTerm, identityCost_eval, power, Monomial.eval]
  have hv : optimalValue shifted.objective.eval shifted.feasible = (↑(1 : ℝ) : EReal) := by
    rw [he]
    have h := optimalValue_affine (p := 0) zero_lt_one 1 identity_no_minimum.1
    rw [mul_zero, zero_add] at h
    exact h
  refine ⟨by simpa using hv, by simpa using shifted.optimalValue_log_of_pos zero_lt_one hv,
    eq_empty_of_forall_notMem fun x hx => ?_⟩
  have h := EReal.coe_eq_coe_iff.mp (hv.symm.trans (mem_minimizers_iff_optimalValue.mp hx).2)
  simp only [he, one_mul] at h
  linarith [identityCost.eval_pos hx.1.1]

private noncomputable def inconsistent : GeometricProgram Unit Empty Bool where
  objective := identityCost
  ineq := Empty.elim
  eqn b := if b then identityTerm else power (1 / 2) 1 (by norm_num)

/-- The equalities `x = 1` and `x/2 = 1` cannot both hold. -/
theorem inconsistent_equalities :
    inconsistent.feasible = ∅ ∧ inconsistent.logFeasible = ∅ ∧
    optimalValue identityCost.eval inconsistent.feasible = ⊤ ∧
    optimalValue identityCost.logEval inconsistent.logFeasible = ⊤ := by
  have h : inconsistent.feasible = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h1 := hx.2.2 true
    have h2 := hx.2.2 false
    simp [inconsistent, identityTerm, power, Monomial.eval] at h1 h2
    linarith
  exact ⟨h, image_eq_empty.mp (inconsistent.exp_image_logFeasible.trans h),
    inconsistent.optimalValues_of_infeasible h⟩

private noncomputable def capped : GeometricProgram Unit Unit Empty where
  objective := pair (power 2 (1 / 2) (by norm_num)) (power 3 1 (by norm_num))
  ineq _ := identityCost
  eqn := Empty.elim

/-- The constraint `x ≤ 1` retains strict positivity and becomes `y ≤ 0`. -/
theorem capped_domain (x y : Unit → ℝ) :
    (x ∈ capped.feasible ↔ 0 < x () ∧ x () ≤ 1) ∧
    (y ∈ capped.logFeasible ↔ y () ≤ 0) := by
  have h (z : Unit → ℝ) : z ∈ capped.feasible ↔ 0 < z () ∧ z () ≤ 1 := by
    simp [Optimlib.GeometricProgram.feasible, capped, identityCost_eval, Unique.forall_iff]
  exact ⟨h x, by rw [capped.mem_logFeasible_iff, h]; simp [exp_pos]⟩

/-- Dropping positivity from the inverse change of variables would allow zero. -/
theorem capped_zero :
    (0 : Unit → ℝ) ∉ capped.feasible ∧ log ∘ (0 : Unit → ℝ) ∈ capped.logFeasible := by
  obtain ⟨hx, hy⟩ := capped_domain 0 (log ∘ 0)
  rw [hx, hy]
  simp

/-- A two-term objective with unequal coefficients and a fractional exponent,
paired with a one-term constraint. -/
theorem capped_fractional (y : Unit → ℝ) :
    capped.objective.eval (fun _ => 1 / 4) = 7 / 4 ∧
    capped.objective.logEval y = log (exp (log 2 + (1 / 2) * y ()) + exp (log 3 + y ())) := by
  constructor
  · simp only [capped, pair_eval, power, Monomial.eval, Fintype.prod_unique, ← sqrt_eq_rpow]
    rw [show √(1 / 4 : ℝ) = 1 / 2 by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    norm_num
  · simp [capped, pair_logEval, Monomial.logAffine_apply, power]

end Optimlib.Examples.GeometricProgram

#print axioms Optimlib.Monomial
#print axioms Optimlib.Posynomial
#print axioms Optimlib.Monomial.eval
#print axioms Optimlib.Monomial.logAffine
#print axioms Optimlib.Posynomial.eval
#print axioms Optimlib.Posynomial.logTerms
#print axioms Optimlib.Posynomial.logEval
#print axioms Optimlib.GeometricProgram
#print axioms Optimlib.GeometricProgram.feasible
#print axioms Optimlib.GeometricProgram.logFeasible
#print axioms Optimlib.Monomial.eval_pos
#print axioms Optimlib.Monomial.logAffine_apply
#print axioms Optimlib.Monomial.log_eval_exp
#print axioms Optimlib.Posynomial.eval_pos
#print axioms Optimlib.Posynomial.logTerms_apply
#print axioms Optimlib.Posynomial.log_eval_exp
#print axioms Optimlib.Posynomial.convexOn_logEval
#print axioms Optimlib.GeometricProgram.convex_logFeasible
#print axioms Optimlib.GeometricProgram.mem_logFeasible_iff
#print axioms Optimlib.GeometricProgram.exp_comp_log
#print axioms Optimlib.GeometricProgram.log_mem_logFeasible_iff
#print axioms Optimlib.GeometricProgram.invOn_log_exp
#print axioms Optimlib.GeometricProgram.exp_image_logFeasible
#print axioms Optimlib.GeometricProgram.mem_logMinimizers_iff
#print axioms Optimlib.GeometricProgram.log_mem_logMinimizers_iff
#print axioms Optimlib.GeometricProgram.le_optimalValue_log_iff
#print axioms Optimlib.GeometricProgram.optimalValues_of_infeasible
#print axioms Optimlib.GeometricProgram.optimalValue_log_of_pos
#print axioms Optimlib.GeometricProgram.optimalValue_log_of_zero
#print axioms Optimlib.GeometricProgram.optimalValue_cases
#print axioms Optimlib.Examples.GeometricProgram.reciprocalSum_minimum
#print axioms Optimlib.Examples.GeometricProgram.identity_no_minimum
#print axioms Optimlib.Examples.GeometricProgram.shifted_unattained
#print axioms Optimlib.Examples.GeometricProgram.inconsistent_equalities
#print axioms Optimlib.Examples.GeometricProgram.capped_domain
#print axioms Optimlib.Examples.GeometricProgram.capped_zero
#print axioms Optimlib.Examples.GeometricProgram.capped_fractional
