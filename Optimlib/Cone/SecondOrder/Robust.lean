/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Basic
public import Optimlib.Problem.Robust

/-!
# Second-order cone constraints for robust linear inequalities

For finite-dimensional decisions, finitely many rows and a linear objective,
the reformulation is an SOCP. The identities also hold for arbitrary objectives.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {I H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {r : ℝ}

/-- Use `r • x` as the vector coordinate, so the SOC test also works at radius zero. -/
theorem robustClosedBall_iff_soc (a x : H) (b : ℝ) (hr : 0 ≤ r) :
    (∀ z ∈ Metric.closedBall a r, ⟪z, x⟫ ≤ b) ↔
      WithLp.toLp 2 (b - ⟪a, x⟫, r • x) ∈ secondOrderCone H := by
  rw [robustClosedBall_iff a x b hr, mem_secondOrderCone]
  change _ ↔ ‖r • x‖ ≤ b - ⟪a, x⟫
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, le_sub_iff_add_le']

/-- The affine image of a centered ball also has a single SOC test. -/
theorem robustAffineBall_iff_soc [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (a : H) (A : E →L[ℝ] H) (x : H) (b : ℝ) (hr : 0 ≤ r) :
    (∀ u ∈ Metric.closedBall 0 r, ⟪a + A u, x⟫ ≤ b) ↔
      WithLp.toLp 2 (b - ⟪a, x⟫, r • A.adjoint x) ∈ secondOrderCone E := by
  rw [robustAffine_iff_supportFunction_le, supportFunction_closedBall _ _ hr,
    inner_zero_left, zero_add, EReal.coe_le_coe_iff, mem_secondOrderCone]
  change _ ↔ ‖r • A.adjoint x‖ ≤ b - ⟪a, x⟫
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

/-- One affine second-order cone constraint per row. -/
def ballSOCPFeasible (a : I → H) (r b : I → ℝ) : Set H :=
  {x | ∀ i, WithLp.toLp 2 (b i - ⟪a i, x⟫, r i • x) ∈ secondOrderCone H}

variable (a : I → H) {ρ : I → ℝ} (b : I → ℝ)

theorem robustFeasible_closedBall (hr : ∀ i, 0 ≤ ρ i) :
    robustFeasible (fun i => Metric.closedBall (a i) (ρ i)) b = ballSOCPFeasible a ρ b :=
  Set.ext fun x => forall_congr' fun i => robustClosedBall_iff_soc (a i) x (b i) (hr i)

theorem robustClosedBall_values (hr : ∀ i, 0 ≤ ρ i) (f : H → ℝ) :
    f '' robustFeasible (fun i => Metric.closedBall (a i) (ρ i)) b =
      f '' ballSOCPFeasible a ρ b := by
  rw [robustFeasible_closedBall a b hr]

theorem robustClosedBall_optimalValue (hr : ∀ i, 0 ≤ ρ i) (f : H → ℝ) :
    optimalValue f (robustFeasible (fun i => Metric.closedBall (a i) (ρ i)) b) =
      optimalValue f (ballSOCPFeasible a ρ b) := by
  rw [robustFeasible_closedBall a b hr]

end Optimlib
