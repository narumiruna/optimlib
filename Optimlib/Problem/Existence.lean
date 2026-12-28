/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Semicontinuity.Basic
public import Optimlib.Problem.Basic

public section

open Bornology Filter

namespace Optimlib

variable {X : Type*} {f : X → ℝ} {S : Set X}

/-- A single nonempty compact sublevel set suffices for attainment. -/
theorem minimizers_nonempty_of_isCompact_sublevel [TopologicalSpace X] {c : ℝ}
    (hc : IsCompact {x ∈ S | f x ≤ c}) (hne : {x ∈ S | f x ≤ c}.Nonempty)
    (hf : LowerSemicontinuousOn f S) : (minimizers f S).Nonempty := by
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hc (hf.mono fun _ h => h.1)
  refine ⟨x, mem_minimizers_iff.mpr ⟨hx.1, fun y hy => ?_⟩⟩
  rcases le_total (f y) c with hyc | hyc
  · exact hmin ⟨hy, hyc⟩
  · exact hx.2.trans hyc

variable [MetricSpace X] [ProperSpace X]

/-- Coercivity along the feasible set makes every closed sublevel set compact. -/
theorem isCompact_sublevel_of_coercive (hS : IsClosed S) (hf : LowerSemicontinuousOn f S)
    (hcoercive : Tendsto f (cobounded X ⊓ 𝓟 S) atTop) (c : ℝ) :
    IsCompact {x ∈ S | f x ≤ c} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · obtain ⟨v, hv, heq⟩ := lowerSemicontinuousOn_iff_preimage_Iic.mp hf c
    change IsClosed (S ∩ f ⁻¹' Set.Iic c)
    rw [heq]
    exact hS.inter hv
  · have h := eventually_inf_principal.mp (hcoercive.eventually (eventually_gt_atTop c))
    exact isBounded_def.mpr (h.mono fun _ hx hy => (hx hy.1).not_ge hy.2)

/-- On a proper metric space, in particular a finite-dimensional real normed space,
a lower semicontinuous coercive objective attains its minimum on a nonempty closed set. -/
theorem minimizers_nonempty_of_coercive (hS : IsClosed S) (hne : S.Nonempty)
    (hf : LowerSemicontinuousOn f S) (hcoercive : Tendsto f (cobounded X ⊓ 𝓟 S) atTop) :
    (minimizers f S).Nonempty := by
  obtain ⟨x, hx⟩ := hne
  exact minimizers_nonempty_of_isCompact_sublevel
    (isCompact_sublevel_of_coercive hS hf hcoercive (f x)) ⟨x, hx, le_rfl⟩ hf

end Optimlib
