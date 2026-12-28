/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.Examples

/-- At one the square map has a surjective derivative. -/
theorem square_preimage_error_bound_at_one :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (1 : ℝ), ∃ u : ℝ, u ^ 2 = 1 ∧
      ‖u - a‖ ≤ C * ‖a ^ 2 - 1‖ := by
  have hnd : ∀ z : ℝ, ∃ d : ℝ, ∃ l ∈ clarkeTangentConeAt ({1} : Set ℝ) (1 ^ 2),
      z = fderiv ℝ (fun a : ℝ => a ^ 2) 1 d + l := by
    intro z
    refine ⟨z / 2, 0, ⟨by simp, fun y _ hy _ _ => ?_⟩, ?_⟩
    · exact ⟨fun _ => 0, tendsto_const_nhds, .of_forall fun n => by simpa using hy n⟩
    · rw [(hasDerivAt_pow 2 (1 : ℝ)).hasFDerivAt.fderiv]
      norm_num
  obtain ⟨C, hC, h⟩ := exists_preimage_error_bound (F := fun a : ℝ => a ^ 2) (x := 1)
    isClosed_singleton (by simp) (by fun_prop) hnd
  exact ⟨C, hC, h.mono fun _ ha => ha 1 rfl⟩

/-- At zero the square map has only one feasible point and no linear error bound. -/
theorem not_square_preimage_error_bound_at_zero :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 (0 : ℝ), ∃ u : ℝ, u ^ 2 = 0 ∧
      ‖u - a‖ ≤ C * ‖a ^ 2 - 0‖ := by
  rintro ⟨C, hC, h⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp h
  obtain ⟨a, ha, hsmall⟩ := exists_between (lt_min hδ (one_div_pos.mpr hC))
  obtain ⟨haδ, haC⟩ := lt_min_iff.mp hsmall
  obtain ⟨u, hu, hle⟩ := hb (y := a) (by simpa [Real.dist_eq, abs_of_pos ha] using haδ)
  rw [sq_eq_zero_iff.mp hu, zero_sub, norm_neg, Real.norm_of_nonneg ha.le, sub_zero,
    Real.norm_of_nonneg (sq_nonneg _), sq, ← mul_assoc] at hle
  exact not_lt_of_ge hle ((mul_lt_iff_lt_one_left ha).mpr ((lt_div_iff₀' hC).mp haC))

end Optimlib.Examples

#print axioms Optimlib.exists_preimage_error_bound
#print axioms Optimlib.Examples.square_preimage_error_bound_at_one
#print axioms Optimlib.Examples.not_square_preimage_error_bound_at_zero
