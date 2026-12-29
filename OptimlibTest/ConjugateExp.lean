import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

open Real

theorem exp_conjugate_at_two :
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) 2 = ↑(2 * log 2 - 2) ∧
      (2 : ℝ) ∈ convexSubdiff (fun x : ℝ => (exp x : EReal)) (log 2) := by
  have hp : IsProperFunction (fun x : ℝ => (exp x : EReal)) :=
    ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have he := fenchelConjugate_exp_of_pos (show (0 : ℝ) < 2 by norm_num)
  refine ⟨he, (fenchelYoung_eq_iff hp _ _).mp ?_⟩
  rw [he, Real.inner_apply, exp_log (by norm_num), ← EReal.coe_add, add_sub_cancel]

theorem exp_conjugate_nonpositive :
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) (-1) = ⊤ ∧
    fenchelConjugate (fun x : ℝ => (exp x : EReal)) 0 = 0 ∧
      ¬ ∃ x : ℝ, -exp x = 0 := by
  refine ⟨fenchelConjugate_exp_of_neg (by norm_num), fenchelConjugate_exp_zero, ?_⟩
  rintro ⟨x, hx⟩
  apply fenchelConjugate_exp_zero_not_attained
  exact ⟨x, by rw [fenchelConjugate_exp_zero, inner_zero_left, ← EReal.coe_sub,
    zero_sub, hx, EReal.coe_zero]⟩

theorem negLog_conjugate_at_neg_two :
    fenchelConjugate negLog (-2) = ↑(-1 - log 2) ∧
      (⟪(-2 : ℝ), (2 : ℝ)⁻¹⟫ : EReal) - negLog 2⁻¹ = fenchelConjugate negLog (-2) := by
  rw [fenchelConjugate_negLog_of_neg (by norm_num), neg_neg, Real.inner_apply, negLog,
    ite_eq_left (by norm_num), log_inv, neg_neg, ← EReal.coe_sub]
  norm_num

theorem negLog_domain_boundaries :
    0 ∉ effectiveDomain negLog ∧ negLog (-1) = ⊤ ∧
      fenchelConjugate negLog 0 = ⊤ ∧ fenchelConjugate negLog 1 = ⊤ := by
  exact ⟨by simp, by norm_num [negLog], fenchelConjugate_negLog_of_nonneg le_rfl,
    fenchelConjugate_negLog_of_nonneg zero_le_one⟩

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem entropy_dual_pair (x : V) :
    fenchelConjugate simplexNegEntropy x = (logSumExp x : EReal) ∧
    fenchelConjugate (fun y => (logSumExp y : EReal)) (softmax x) = ↑(negEntropy (softmax x)) ∧
    softmax x ∈ convexSubdiff (fun y => (logSumExp y : EReal)) x := by
  have hp := isProperFunction_simplexNegEntropy (ι := Fin 3)
  have hc := convex_realEpigraph_simplexNegEntropy (ι := Fin 3)
  have hl := lowerSemicontinuous_simplexNegEntropy (ι := Fin 3)
  rw [← fenchelConjugate_simplexNegEntropy, fenchelMoreau hp hc hl,
    simplexNegEntropy_of_mem (softmax_mem_probabilitySimplex x),
    ← mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hp hc hl,
    ← fenchelYoung_eq_iff hp, simplexNegEntropy_of_mem (softmax_mem_probabilitySimplex x),
    fenchelConjugate_simplexNegEntropy, ← EReal.coe_add]
  have h := (inner_sub_negEntropy_eq_logSumExp_iff x (softmax_mem_probabilitySimplex x)).mpr rfl
  exact ⟨rfl, rfl, congrArg (fun r : ℝ => (r : EReal)) (sub_eq_iff_eq_add'.mp h)⟩

theorem entropy_edge_and_exterior :
    let p : V := !₂[2⁻¹, 2⁻¹, 0]
    fenchelConjugate (fun x => (logSumExp x : EReal)) p = ↑(-log 2) ∧
    (¬ ∃ x, (⟪p, x⟫ : EReal) - (logSumExp x : EReal) =
      fenchelConjugate (fun y => (logSumExp y : EReal)) p) ∧
    fenchelConjugate (fun x => (logSumExp x : EReal)) (!₂[1, 1, 0] : V) = ⊤ := by
  intro p
  have hp : p ∈ probabilitySimplex (Fin 3) := by
    norm_num [p, mem_probabilitySimplex, Fin.sum_univ_succ, Fin.forall_fin_succ]
  refine ⟨?_, ?_, fenchelConjugate_logSumExp_of_notMem ?_⟩
  · rw [fenchelConjugate_logSumExp, simplexNegEntropy_of_mem hp]
    apply congrArg (fun r : ℝ => (r : EReal))
    simp [negEntropy, p, Fin.sum_univ_three, log_inv, -Real.log_zero]
    ring
  · rw [fenchelConjugate_logSumExp_attained_iff hp]
    exact fun h => lt_irrefl (0 : ℝ) (h 2)
  · norm_num [mem_probabilitySimplex, Fin.sum_univ_succ]

end Optimlib.Examples

#print axioms Optimlib.fenchelConjugate_exp_of_pos
#print axioms Optimlib.fenchelConjugate_exp_zero
#print axioms Optimlib.fenchelConjugate_exp_zero_not_attained
#print axioms Optimlib.fenchelConjugate_exp_of_neg
#print axioms Optimlib.negLog
#print axioms Optimlib.effectiveDomain_negLog
#print axioms Optimlib.fenchelConjugate_negLog_of_neg
#print axioms Optimlib.fenchelConjugate_negLog_of_nonneg
#print axioms Optimlib.Examples.exp_conjugate_at_two
#print axioms Optimlib.Examples.exp_conjugate_nonpositive
#print axioms Optimlib.Examples.negLog_conjugate_at_neg_two
#print axioms Optimlib.Examples.negLog_domain_boundaries
#print axioms Optimlib.Examples.entropy_dual_pair
#print axioms Optimlib.Examples.entropy_edge_and_exterior
