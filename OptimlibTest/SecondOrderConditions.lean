/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

open NLP

private def halfLine : Unit → ℝ → ℝ := fun _ => id
private def halfLineEq : Empty → ℝ → ℝ := Empty.elim

private theorem halfLine_licq : LICQ halfLine halfLineEq 0 := by
  apply LinearIndependent.of_subsingleton (.inl ⟨(), rfl⟩)
  change gradient (id : ℝ → ℝ) 0 ≠ 0
  simp [gradient_eq_deriv']

/-- For `min x²` with `x ≤ 0`, `-1` is critical even though the active constraint
strictly decreases. Imposing a linearized equality here would discard this direction. -/
theorem halfLine_zero_multiplier_strict :
    let f := fun x : ℝ => x ^ 2
    KKT f halfLine halfLineEq 0 0 0 ∧ () ∈ activeSet halfLine 0 ∧
      (-1 : ℝ) ∈ criticalCone f halfLine halfLineEq 0 ∧
      ⟪gradient (halfLine ()) 0, (-1 : ℝ)⟫ < 0 := by
  intro f
  have hf : gradient f 0 = 0 := by simp [f, gradient_eq_deriv']
  have hs : ⟪gradient (halfLine ()) 0, (-1 : ℝ)⟫ < 0 := by
    simp [halfLine, gradient_eq_deriv']
  refine ⟨⟨⟨fun _ => le_rfl, fun j => j.elim⟩, fun _ => le_rfl, fun _ => zero_mul _,
    by simp [hf]⟩, rfl, ⟨⟨fun _ _ => hs.le, fun j => j.elim⟩, ?_⟩, hs⟩
  rw [hf, inner_zero_left]

/-- The necessary condition applies to the inward direction at the minimum of `x²`. -/
theorem halfLine_lagrangianHessian_nonneg :
    0 ≤ lagrangianHessian (fun x : ℝ => x ^ 2) halfLine halfLineEq 0 0 0 (-1) := by
  obtain ⟨hk, _, hd, _⟩ := halfLine_zero_multiplier_strict
  have hm : IsMinOn (fun x : ℝ => x ^ 2) (feasibleSet halfLine halfLineEq) 0 :=
    fun y _ => by simpa using sq_nonneg y
  exact halfLine_licq.lagrangianHessian_nonneg hk hm.isLocalMinOn (contDiffAt_id.pow 2)
    (fun _ => contDiffAt_id) (fun j => j.elim) hd

/-- Replacing the objective by `-x` gives multiplier `1`, so the linearized inequality
is now an equality on the critical cone. -/
theorem halfLine_positive_multiplier_eq {d : ℝ}
    (hd : d ∈ criticalCone Neg.neg halfLine halfLineEq 0) : d = 0 := by
  have hk : KKT Neg.neg halfLine halfLineEq 0 (fun _ => 1) 0 := by
    refine ⟨⟨fun _ => le_rfl, fun j => j.elim⟩, fun _ => zero_le_one, fun _ => mul_zero _, ?_⟩
    simp [halfLine, gradient_eq_deriv']
  simpa [halfLine, gradient_eq_deriv'] using
    hk.inner_gradient_eq_zero_of_pos hd (i := ()) zero_lt_one

end Optimlib.Examples

#print axioms Optimlib.NLP.criticalCone
#print axioms Optimlib.NLP.lagrangian
#print axioms Optimlib.NLP.lagrangianHessian
#print axioms Optimlib.NLP.contDiffAt_lagrangian
#print axioms Optimlib.NLP.KKT.lagrangian_eq
#print axioms Optimlib.NLP.KKT.lagrangian_le
#print axioms Optimlib.NLP.KKT.fderiv_lagrangian
#print axioms Optimlib.NLP.KKT.inner_gradient_eq_zero_of_pos
#print axioms Optimlib.NLP.LICQ.criticalCone_subset_posTangentConeAt
#print axioms Optimlib.NLP.LICQ.lagrangianHessian_nonneg
#print axioms Optimlib.NLP.LICQ.exists_kkt_lagrangianHessian_nonneg
#print axioms Optimlib.Examples.halfLine_zero_multiplier_strict
#print axioms Optimlib.Examples.halfLine_lagrangianHessian_nonneg
#print axioms Optimlib.Examples.halfLine_positive_multiplier_eq
