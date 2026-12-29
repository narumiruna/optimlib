/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem logSumExp_singleton (x : EuclideanSpace ℝ (Fin 1)) :
    logSumExp x = x 0 ∧ softmax x 0 = 1 := by
  simp [logSumExp, softmax, Real.exp_ne_zero]

theorem logSumExp_two_zero :
    logSumExp (0 : V) = Real.log 2 ∧ softmax (0 : V) = !₂[1 / 2, 1 / 2] ∧
      fenchelConjugate simplexNegEntropy (0 : V) = (Real.log 2 : EReal) := by
  have h : logSumExp (0 : V) = Real.log 2 := by norm_num [logSumExp, Fin.sum_univ_two]
  refine ⟨h, PiLp.ext ?_, ?_⟩
  · norm_num [softmax, Fin.sum_univ_two, Fin.forall_fin_two]
  · simp only [fenchelConjugate_simplexNegEntropy, h]

/-- The two-point vertex has finite reverse conjugate but no maximizing logits. -/
theorem logSumExp_vertex_unattained :
    let p : V := !₂[1, 0]
    fenchelConjugate (fun x => (logSumExp x : EReal)) p = 0 ∧
      ¬ ∃ x, (⟪p, x⟫ : EReal) - (logSumExp x : EReal) =
        fenchelConjugate (fun y => (logSumExp y : EReal)) p := by
  intro p
  have hp : p ∈ probabilitySimplex (Fin 2) := by
    norm_num [p, mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  constructor
  · rw [fenchelConjugate_logSumExp, simplexNegEntropy_of_mem hp]
    simp [negEntropy, p, Fin.sum_univ_two]
  · rw [fenchelConjugate_logSumExp_attained_iff hp]
    exact fun h => lt_irrefl (0 : ℝ) (h 1)

/-- Unit total mass without nonnegativity, or nonnegativity without unit total mass,
is insufficient for a finite reverse conjugate. -/
theorem logSumExp_outside_simplex :
    fenchelConjugate (fun x => (logSumExp x : EReal)) !₂[2, -1] = ⊤ ∧
    fenchelConjugate (fun x => (logSumExp x : EReal)) !₂[1, 1] = ⊤ := by
  constructor <;> apply fenchelConjugate_logSumExp_of_notMem <;>
    norm_num [mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]

/-- With no coordinates the translation identity fails for the totalized logarithm. -/
theorem logSumExp_empty_shift_fails :
    let x : EuclideanSpace ℝ (Fin 0) := 0
    logSumExp (x + (1 : ℝ) • WithLp.toLp 2 (fun _ => (1 : ℝ))) ≠ logSumExp x + 1 := by
  simp [logSumExp]

end Optimlib.Examples

#print axioms Optimlib.logSumExp
#print axioms Optimlib.softmax
#print axioms Optimlib.sum_exp_pos
#print axioms Optimlib.softmax_pos
#print axioms Optimlib.sum_softmax
#print axioms Optimlib.softmax_mem_probabilitySimplex
#print axioms Optimlib.logSumExp_add_const
#print axioms Optimlib.log_softmax
#print axioms Optimlib.relativeEntropy_softmax
#print axioms Optimlib.inner_sub_negEntropy_le_logSumExp
#print axioms Optimlib.inner_sub_negEntropy_eq_logSumExp_iff
#print axioms Optimlib.fenchelConjugate_simplexNegEntropy
#print axioms Optimlib.convexOn_logSumExp
#print axioms Optimlib.fenchelConjugate_logSumExp
#print axioms Optimlib.fenchelConjugate_logSumExp_of_notMem
#print axioms Optimlib.fenchelConjugate_logSumExp_attained_iff
#print axioms Optimlib.Examples.logSumExp_singleton
#print axioms Optimlib.Examples.logSumExp_two_zero
#print axioms Optimlib.Examples.logSumExp_vertex_unattained
#print axioms Optimlib.Examples.logSumExp_outside_simplex
#print axioms Optimlib.Examples.logSumExp_empty_shift_fails
