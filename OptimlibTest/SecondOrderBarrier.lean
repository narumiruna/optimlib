/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "K" => (secondOrderCone ℝ : Set V)

theorem socBarrier_positive :
    socDet (vec (2, 1)) = 3 ∧ vec (2, 1) ∈ interior K ∧
      socLogBarrier (vec (2, 1)) = -Real.log 3 := by
  norm_num [mem_interior_secondOrderCone, socLogBarrier, socDet]

/-- The vector component contributes with the opposite sign to the scalar component. -/
theorem socBarrier_vector_derivative :
    HasDerivAt (fun t : ℝ => socLogBarrier (vec (2, 1) + t • vec (0, 1))) (2 / 3) 0 := by
  apply (hasDerivAt_socLogBarrier socBarrier_positive.2.1 (vec (0, 1))).congr_deriv
  rw [socLogBarrierGradient, real_inner_smul_left, socReflect_inner]
  norm_num [socDet]

/-- The opposite sheet has the same determinant but lies outside the barrier domain. -/
theorem socBarrier_negative_sheet :
    socDet (vec (-2, 1)) = 3 ∧ vec (-2, 1) ∉ socLogBarrierDomain ℝ := by
  norm_num [socLogBarrierDomain, socDet]

theorem socBarrier_boundary :
    vec (1, 1) ∈ secondOrderCone ℝ ∧ socDet (vec (1, 1)) = 0 ∧
      vec (1, 1) ∉ socLogBarrierDomain ℝ := by
  norm_num [socLogBarrierDomain, socDet]

/-- Fix the vector coordinate at one. The multiplier is nonzero and the gap is three. -/
theorem socBarrier_central_gap :
    let A := WithLp.sndL 2 ℝ ℝ ℝ
    (1 : ℝ) ∈ conicDualFeasible (secondOrderCone ℝ) A (vec (2, 0)) ∧
      ⟪vec (2, 0), vec (2, 1)⟫ - ⟪(1 : ℝ), (1 : ℝ)⟫ = 3 := by
  let A := WithLp.sndL 2 ℝ ℝ ℝ
  have ha : A.adjoint 1 = vec (0, 1) := by
    apply ext_inner_left ℝ
    intro z
    simp [ContinuousLinearMap.adjoint_inner_right, A, WithLp.prod_inner_apply]
  have hc : vec (2, 0) - A.adjoint 1 =
      (-(3 / 2 : ℝ)) • socLogBarrierGradient (vec (2, 1)) := by
    rw [ha, socLogBarrierGradient, smul_smul, socBarrier_positive.1]
    norm_num [socReflect, WithLp.ext_iff, Prod.ext_iff]
  simpa only [show (2 : ℝ) * (3 / 2) = 3 by norm_num] using
    socp_dualFeasible_gap_of_central (by norm_num : 0 < (3 / 2 : ℝ))
      (show A (vec (2, 1)) = 1 from rfl) socBarrier_positive.2.1 hc

/-- Two blocks share one parameter, so the contributions to the gap add. -/
theorem socBarrier_two_blocks :
    let x := WithLp.toLp 2 (fun _ : Fin 2 => vec (2, 1))
    let c := WithLp.toLp 2 (fun _ : Fin 2 => vec (2, -1))
    let A : PiLp 2 (fun _ : Fin 2 => V) →L[ℝ] ℝ := 0
    (0 : ℝ) ∈ conicDualFeasible (productCone fun _ : Fin 2 => secondOrderCone ℝ) A c ∧
      ⟪c, x⟫ - ⟪(0 : ℝ), (0 : ℝ)⟫ = 6 := by
  intro x c A
  have hx : x ∈ interior (productCone (fun _ : Fin 2 => secondOrderCone ℝ) : Set _) :=
    mem_interior_socBlocks.mpr fun _ => socBarrier_positive.2.1
  have hc : ∀ i, (c - A.adjoint 0) i = (-(3 / 2 : ℝ)) • socLogBarrierGradient (x i) := by
    intro i
    norm_num [x, c, socLogBarrierGradient, socDet, socReflect, smul_smul]
  have h := socpBlocks_dualFeasible_gap_of_central (by norm_num : 0 < (3 / 2 : ℝ))
    (show A x = 0 from rfl) hx hc
  norm_num at h ⊢
  exact h

end Optimlib.Examples

#print axioms Optimlib.socDet
#print axioms Optimlib.socLogBarrierDomain
#print axioms Optimlib.socLogBarrierDomain_eq_interior
#print axioms Optimlib.socDet_pos
#print axioms Optimlib.socLogBarrier
#print axioms Optimlib.socLogBarrierGradient
#print axioms Optimlib.hasDerivAt_socDet
#print axioms Optimlib.hasDerivAt_socLogBarrier
#print axioms Optimlib.neg_smul_socLogBarrierGradient_mem_interior
#print axioms Optimlib.inner_socLogBarrierGradient_self
#print axioms Optimlib.socp_dualFeasible_gap_of_central
#print axioms Optimlib.mem_interior_socBlocks
#print axioms Optimlib.hasDerivAt_socBlocksLogBarrier
#print axioms Optimlib.socpBlocks_dualFeasible_gap_of_central
#print axioms Optimlib.Examples.socBarrier_positive
#print axioms Optimlib.Examples.socBarrier_vector_derivative
#print axioms Optimlib.Examples.socBarrier_negative_sheet
#print axioms Optimlib.Examples.socBarrier_boundary
#print axioms Optimlib.Examples.socBarrier_central_gap
#print axioms Optimlib.Examples.socBarrier_two_blocks
