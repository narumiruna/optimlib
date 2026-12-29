/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.Jordan
public import Optimlib.Problem.ConicProgram

/-!
# Semidefinite programs in trace form

Minimize `tr(CX)` subject to `A X = b` and `X ⪰ 0`. The dual slack is `S = C - A* y`.
For a feasible pair, equality of the objective values is equivalent to `XS = 0`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {A : SymmetricMatrix ι →L[ℝ] Y} {b y : Y} {c x : SymmetricMatrix ι}

theorem mem_sdpFeasible_iff :
    x ∈ conicFeasible (positiveSemidefiniteCone ι) A b ↔ A x = b ∧ x.toMatrix.PosSemidef :=
  Iff.rfl

variable [CompleteSpace Y]

/-- Self-duality makes dual feasibility a positive semidefiniteness test on the slack. -/
theorem mem_sdpDualFeasible_iff :
    y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c ↔
      (c - A.adjoint y).toMatrix.PosSemidef := by
  rw [conicDualFeasible, Set.mem_ofPred_eq, innerDual_positiveSemidefiniteCone,
    mem_positiveSemidefiniteCone]

/-- The trace gap identity does not require the dual slack to be positive semidefinite. -/
theorem sdp_gap_eq_trace (hx : x ∈ conicFeasible (positiveSemidefiniteCone ι) A b)
    (c : SymmetricMatrix ι) (y : Y) :
    (c.toMatrix * x.toMatrix).trace - ⟪b, y⟫ =
      (x.toMatrix * (c - A.adjoint y).toMatrix).trace :=
  (conic_gap_eq hx c y).trans (real_inner_comm _ _)

theorem sdp_weak_duality (hx : x ∈ conicFeasible (positiveSemidefiniteCone ι) A b)
    (hy : y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c) :
    ⟪b, y⟫ ≤ (c.toMatrix * x.toMatrix).trace :=
  conic_weak_duality hx hy

/-- For a feasible pair, zero gap forces the full matrix product to vanish. -/
theorem sdp_eq_iff_mul_eq_zero (hx : x ∈ conicFeasible (positiveSemidefiniteCone ι) A b)
    (hy : y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c) :
    (c.toMatrix * x.toMatrix).trace = ⟪b, y⟫ ↔
      x.toMatrix * (c - A.adjoint y).toMatrix = 0 := by
  rw [← sub_eq_zero, sdp_gap_eq_trace hx]
  exact trace_mul_eq_zero_iff_of_posSemidef hx.2 (mem_sdpDualFeasible_iff.mp hy)

/-- A complementary feasible pair certifies both optima without strict feasibility. -/
theorem sdp_optimal_of_mul_eq_zero (hx : x ∈ conicFeasible (positiveSemidefiniteCone ι) A b)
    (hy : y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c)
    (h : x.toMatrix * (c - A.adjoint y).toMatrix = 0) :
    x ∈ minimizers (fun z => (c.toMatrix * z.toMatrix).trace)
      (conicFeasible (positiveSemidefiniteCone ι) A b) ∧
    y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible (positiveSemidefiniteCone ι) A c) :=
  conic_optimal_of_eq hx hy ((sdp_eq_iff_mul_eq_zero hx hy).mpr h)

namespace SymmetricMatrix

/-- The trace constraint is the Frobenius pairing with the identity matrix. -/
noncomputable def traceCLM (ι : Type*) [Fintype ι] [DecidableEq ι] : SymmetricMatrix ι →L[ℝ] ℝ :=
  innerSL ℝ 1

variable [DecidableEq ι]

@[simp] theorem traceCLM_apply (x : SymmetricMatrix ι) :
    traceCLM ι x = x.toMatrix.trace := by
  rw [traceCLM, innerSL_apply_apply, inner_eq_trace, toMatrix_one, Matrix.one_mul]

@[simp] theorem adjoint_traceCLM_apply (y : ℝ) :
    (traceCLM ι).adjoint y = y • (1 : SymmetricMatrix ι) := by
  rw [traceCLM, ContinuousLinearMap.adjoint_innerSL_apply]
  rfl

end SymmetricMatrix

end Optimlib
