/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Basic
public import Optimlib.Problem.Reformulation

/-!
# The residual norm as a second-order cone constraint

The optimization variables are `(x, t)`. The cone coordinates are `(t, A x - b)`.
The restriction on `x` is arbitrary, not necessarily a conic constraint.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : U →L[ℝ] Y) (b : Y) (S : Set U)

/-- Feasible pairs for the scalar-first cone lift of a residual norm. -/
def socResidualEpigraph : Set (U × ℝ) :=
  {p | p.1 ∈ S ∧ WithLp.toLp 2 (p.2, A p.1 - b) ∈ secondOrderCone Y}

theorem socResidualEpigraph_eq :
    socResidualEpigraph A b S = {p : U × ℝ | p.1 ∈ S ∧ ‖A p.1 - b‖ ≤ p.2} := by
  simp [socResidualEpigraph, mem_secondOrderCone]

/-- The lift preserves the extended value, even on an empty domain. -/
theorem optimalValue_socResidualEpigraph :
    optimalValue Prod.snd (socResidualEpigraph A b S) =
      optimalValue (fun x => ‖A x - b‖) S := by
  rw [socResidualEpigraph_eq]
  exact optimalValue_epigraph (fun x => ‖A x - b‖) S

/-- An optimal pair has exactly the residual height, not merely an upper bound. -/
theorem mem_minimizers_socResidualEpigraph_iff (x : U) (t : ℝ) :
    (x, t) ∈ minimizers Prod.snd (socResidualEpigraph A b S) ↔
      x ∈ minimizers (fun y => ‖A y - b‖) S ∧ t = ‖A x - b‖ := by
  rw [socResidualEpigraph_eq]
  exact mem_minimizers_epigraph_iff (fun y => ‖A y - b‖) S x t

end Optimlib
