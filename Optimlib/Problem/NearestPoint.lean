/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Projection
public import Optimlib.Problem.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H]

/-- Half the squared distance to a fixed point `z`. -/
noncomputable def halfSquaredDist (z x : H) : ℝ := ‖x - z‖ ^ 2 / 2

private theorem mem_minimizers_halfSquaredDist_iff_norm_eq_iInf {S : Set H} (z p : H) :
    p ∈ minimizers (halfSquaredDist z) S ↔ p ∈ S ∧ ‖z - p‖ = ⨅ w : S, ‖z - (w : H)‖ := by
  rw [mem_minimizers_iff, isMinOn_iff]
  refine and_congr_right fun hp => ?_
  let : Nonempty S := ⟨⟨p, hp⟩⟩
  have hb : BddBelow (Set.range fun w : S => ‖z - (w : H)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
  rw [le_antisymm_iff, and_iff_left (ciInf_le hb ⟨p, hp⟩), le_ciInf_iff hb]
  simp only [Subtype.forall, halfSquaredDist, div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2),
    sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_rev _ z]

variable [InnerProductSpace ℝ H]

/-- Variational inequality for a nearest point in a convex set. -/
theorem mem_minimizers_halfSquaredDist_iff {S : Set H} (hc : Convex ℝ S) (z p : H) :
    p ∈ minimizers (halfSquaredDist z) S ↔ p ∈ S ∧ ∀ w ∈ S, 0 ≤ ⟪p - z, w - p⟫ := by
  rw [mem_minimizers_halfSquaredDist_iff_norm_eq_iInf]
  refine and_congr_right fun hp => ?_
  rw [norm_eq_iInf_iff_real_inner_le_zero hc hp, ← neg_sub p z]
  simp only [inner_neg_left, neg_nonpos]

variable [CompleteSpace H]

/-- A nonempty closed convex set in a real Hilbert space has a unique nearest point to `z`. -/
theorem existsUnique_nearestPoint {S : Set H} (hne : S.Nonempty) (hcl : IsClosed S)
    (hc : Convex ℝ S) (z : H) : ∃! p, p ∈ minimizers (halfSquaredDist z) S := by
  simp_rw [mem_minimizers_halfSquaredDist_iff_norm_eq_iInf]
  exact existsUnique_norm_eq_iInf_of_closed_convex hne hcl hc z

/-- The cone projection minimizes half the squared distance over the cone. -/
theorem mem_minimizers_iff_coneProjection (K : ProperCone ℝ H) (z p : H) :
    p ∈ minimizers (halfSquaredDist z) (K : Set H) ↔ coneProjection K z = p :=
  (mem_minimizers_halfSquaredDist_iff_norm_eq_iInf z p).trans (coneProjection_eq_iff K z p).symm

/-- Optimality over a cone is equivalent to complementarity with its positive dual. -/
theorem mem_minimizers_iff_coneComplementarity (K : ProperCone ℝ H) (z p : H) :
    p ∈ minimizers (halfSquaredDist z) (K : Set H) ↔
      p ∈ K ∧ p - z ∈ ProperCone.innerDual (K : Set H) ∧ ⟪p, p - z⟫ = 0 := by
  rw [mem_minimizers_iff_coneProjection, ← coneProjection_sub_eq_iff, sub_sub_cancel]

end Optimlib
