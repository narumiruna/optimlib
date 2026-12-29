/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Directed edges, competing costs and a capacity obstruction
-/

set_option autoImplicit false

open scoped RealInnerProductSpace Matrix

namespace Optimlib.Examples.IntegralFlow

open IntegerPolyhedron

/-- The first edge is a loop, the next two are parallel, the last reverses them. -/
theorem incidence_columns :
    incidence ![0, 0, 0, 1] ![0, 1, 1, 0] = (!![0, -1, -1, 1; 0, 1, 1, -1] :
      Matrix (Fin 2) (Fin 4) ℤ) ∧
    (!![0, -1, -1, 1; 0, 1, 1, -1] : Matrix (Fin 2) (Fin 4) ℤ).IsTotallyUnimodular := by
  have h : incidence ![0, 0, 0, 1] ![0, 1, 1, 0] = (!![0, -1, -1, 1; 0, 1, 1, -1] :
      Matrix (Fin 2) (Fin 4) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num
  exact ⟨h, h ▸ incidence_tu _ _⟩

theorem empty_graph :
    (incidence (id : Empty → Empty) id).IsTotallyUnimodular ∧
    flowFeasible (id : Empty → Empty) id 0 0 = Set.univ := by
  refine ⟨incidence_tu _ _, Set.eq_univ_of_forall fun x => ?_⟩
  exact ⟨Subsingleton.elim _ _, (fun i => nomatch i), fun i => nomatch i⟩

def src : Fin 2 → Fin 2 := fun _ => 0
def dst : Fin 2 → Fin 2 := fun _ => 1

local notation "X" => EuclideanSpace ℝ (Fin 2)
noncomputable def c : X := !₂[2, 5]
noncomputable def S (m : ℤ) : Set X := flowFeasible src dst ![-m, m] ![1, 1]

theorem balance {x : X} {m : ℤ} (hx : x ∈ S m) : x 0 + x 1 = (m : ℝ) := by
  have he := congrFun (mem_flowFeasible_iff _ _ |>.mp hx).1 1
  simpa [integerPoint, Matrix.mulVec, dotProduct, src, dst, Fin.sum_univ_two] using he

theorem cheap_edge : ![1, 0] ∈ Z (S 1) := by
  rw [mem_Z_iff, S, mem_flowFeasible_integer_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> norm_num [src, dst, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num

theorem parallel :
    ι ![1, 0] ∈ minimizers (fun x => ⟪c, x⟫) (S 1) ∧
    optimalValue (fun x => ⟪c, x⟫) (S 1) = ((2 : ℝ) : EReal) ∧
    optimalValue (fun z => ⟪c, ι z⟫) (Z (S 1)) = ((2 : ℝ) : EReal) := by
  have hcost : ⟪c, ι ![1, 0]⟫ = (2 : ℝ) := by
    norm_num [c, PiLp.inner_apply, Fin.sum_univ_two]
  have ho : ι ![1, 0] ∈ minimizers (fun x => ⟪c, x⟫) (S 1) := by
    refine ⟨cheap_edge, ?_⟩
    intro x hx
    have he := balance hx
    have hp : 0 ≤ x 1 := hx.2.1 1
    norm_num [hcost, c, PiLp.inner_apply, Fin.sum_univ_two] at he ⊢
    linarith
  have hv := (mem_minimizers_iff_optimalValue.mp ho).2
  rw [hcost] at hv
  rw [← optimalValue_eq_integer_of_integral (show Integral (S 1) from
    integral_flowFeasible _ _ _ _) c]
  exact ⟨ho, hv, hv⟩

theorem capacity_obstruction : (∑ i, (![-3, 3] : Fin 2 → ℤ) i) = 0 ∧ S 3 = ∅ := by
  refine ⟨by norm_num [Fin.sum_univ_two], Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro x hx
  have he := balance hx
  have h₀ := hx.2.2 0
  have h₁ := hx.2.2 1
  norm_num [integerPoint] at he h₀ h₁
  linarith

end Optimlib.Examples.IntegralFlow

#print axioms Optimlib.incidence
#print axioms Optimlib.incidence_apply
#print axioms Optimlib.incidence_tu
#print axioms Optimlib.flowFeasible
#print axioms Optimlib.mem_flowFeasible_iff
#print axioms Optimlib.mem_flowFeasible_integer_iff
#print axioms Optimlib.flowFeasible_eq_P
#print axioms Optimlib.integral_flowFeasible
#print axioms Optimlib.isCompact_flowFeasible
#print axioms Optimlib.exists_integral_flow_minimizer
#print axioms Optimlib.Examples.IntegralFlow.incidence_columns
#print axioms Optimlib.Examples.IntegralFlow.empty_graph
#print axioms Optimlib.Examples.IntegralFlow.src
#print axioms Optimlib.Examples.IntegralFlow.dst
#print axioms Optimlib.Examples.IntegralFlow.c
#print axioms Optimlib.Examples.IntegralFlow.S
#print axioms Optimlib.Examples.IntegralFlow.balance
#print axioms Optimlib.Examples.IntegralFlow.cheap_edge
#print axioms Optimlib.Examples.IntegralFlow.parallel
#print axioms Optimlib.Examples.IntegralFlow.capacity_obstruction
