/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Optimlib.Problem.Basic

/-!
# Certificates for standard-form conic programs

Minimize `⟪c, x⟫` on `A x = b`, `x ∈ K`. The dual maximizes `⟪b, y⟫` subject to
positive-dual membership of `c - A.adjoint y`. No interior is required to verify a certificate.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def conicFeasible (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) : Set X :=
  {x | A x = b ∧ x ∈ K}

variable [CompleteSpace X] [CompleteSpace Y]

noncomputable def conicDualFeasible (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) : Set Y :=
  {y | c - A.adjoint y ∈ ProperCone.innerDual (K : Set X)}

variable {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {x c : X} {b y : Y}

theorem conic_gap_eq (hx : x ∈ conicFeasible K A b) (c : X) (y : Y) :
    ⟪c, x⟫ - ⟪b, y⟫ = ⟪c - A.adjoint y, x⟫ := by
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left, hx.1, real_inner_comm b y]

theorem conic_weak_duality (hx : x ∈ conicFeasible K A b) (hy : y ∈ conicDualFeasible K A c) :
    ⟪b, y⟫ ≤ ⟪c, x⟫ := by
  rw [← sub_nonneg, conic_gap_eq hx, real_inner_comm]
  exact ProperCone.mem_innerDual.mp hy hx.2

theorem conic_optimal_of_eq (hx : x ∈ conicFeasible K A b) (hy : y ∈ conicDualFeasible K A c)
    (heq : ⟪c, x⟫ = ⟪b, y⟫) :
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b) ∧
      y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible K A c) := by
  exact ⟨⟨hx, fun _ hz => heq.le.trans (conic_weak_duality hz hy)⟩,
    ⟨hy, fun _ hw => neg_le_neg ((conic_weak_duality hx hw).trans heq.le)⟩⟩

theorem conic_optimal_of_complementary (hx : x ∈ conicFeasible K A b)
    (hy : y ∈ conicDualFeasible K A c) (h : ⟪c - A.adjoint y, x⟫ = 0) :
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b) ∧
      y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible K A c) :=
  conic_optimal_of_eq hx hy (sub_eq_zero.mp ((conic_gap_eq hx c y).trans h))

end Optimlib
