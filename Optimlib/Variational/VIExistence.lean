/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Brouwer

/-!
# Existence for variational inequalities on compact sets

Apply Brouwer's theorem to the projected forward step with step size one.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {C : Set H} {F : H → H}

/-- A continuous field on a nonempty compact convex set admits a VI solution.
No monotonicity assumption is needed. -/
theorem exists_isVISolution_compact_convex (hne : C.Nonempty) (hk : IsCompact C)
    (hc : Convex ℝ C) (hF : ContinuousOn F C) : ∃ x, IsVISolution C F x := by
  obtain ⟨x, _, hx⟩ := exists_fixedPoint_compact_convex hne hk hc
    (continuousOn_viStep hne hk.isClosed hc hF 1) (fun _ _ => metricProjection_mem _ _ _ _)
  exact ⟨x, (isVISolution_iff_projection_eq hne hk.isClosed hc zero_lt_one F x).mpr hx⟩

end Optimlib
