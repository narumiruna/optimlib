/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- The derivative condition printed in Assumption 2.1(b) is incompatible with part (a). -/
theorem no_negSmoothing_with_antitone_deriv :
    ¬ ∃ φ : ℝ → ℝ → ℝ, IsNegSmoothing φ ∧ ∀ μ, 0 < μ → Antitone (deriv (φ μ)) := by
  rintro ⟨φ, h, ha⟩
  exact h.not_antitone_deriv ha

/-- The square-root family satisfies part (a) and has antitone function values. -/
theorem sqrtNegSmoothing_antitone_values :
    IsNegSmoothing sqrtNegSmoothing ∧ ∀ μ, 0 < μ → Antitone (sqrtNegSmoothing μ) :=
  ⟨isNegSmoothing_sqrtNegSmoothing, antitone_sqrtNegSmoothing⟩

/-- The error is uniformly bounded by the parameter and attains this bound at zero. -/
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
