/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- Assumption 2.1(a) and (b). -/
theorem no_negSmoothing_with_antitone_deriv :
    ¬ ∃ φ : ℝ → ℝ → ℝ, IsNegSmoothing φ ∧ ∀ μ, 0 < μ → Antitone (deriv (φ μ)) := by
  rintro ⟨φ, h, ha⟩
  exact h.not_antitone_deriv ha

/-- Assumption 2.1(a). -/
theorem sqrtNegSmoothing_antitone_values :
    IsNegSmoothing sqrtNegSmoothing ∧ ∀ μ, 0 < μ → Antitone (sqrtNegSmoothing μ) :=
  ⟨isNegSmoothing_sqrtNegSmoothing, antitone_sqrtNegSmoothing⟩

theorem sqrtNegSmoothing_sharp_error (μ : ℝ) (hμ : 0 < μ) :
    IsGreatest (Set.range fun t => sqrtNegSmoothing μ t - max (-t) 0) μ := by
  refine ⟨⟨0, by simp [sqrtNegSmoothing_zero μ hμ]⟩, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact sub_le_iff_le_add'.mpr (sqrtNegSmoothing_bounds μ hμ t).2

end Optimlib.Examples

#print axioms Optimlib.IsNegSmoothing
#print axioms Optimlib.IsNegSmoothing.not_antitone_deriv
#print axioms Optimlib.sqrtNegSmoothing
#print axioms Optimlib.sqrtNegSmoothing_zero
#print axioms Optimlib.sqrtNegSmoothing_bounds
#print axioms Optimlib.isNegSmoothing_sqrtNegSmoothing
#print axioms Optimlib.antitone_sqrtNegSmoothing
#print axioms Optimlib.Examples.no_negSmoothing_with_antitone_deriv
#print axioms Optimlib.Examples.sqrtNegSmoothing_antitone_values
#print axioms Optimlib.Examples.sqrtNegSmoothing_sharp_error
