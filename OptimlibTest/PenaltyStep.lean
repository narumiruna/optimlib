/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

noncomputable section

local notation "Ray" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))
local notation "Point" => PiLp 2 (fun _ : Unit => Ray)

def penaltyPoint (t : ℝ) : Point := WithLp.toLp 2 fun _ => WithLp.toLp 2 (t, 0)

theorem penaltyPoint_violation (t : ℝ) :
    socPenaltyViolation (penaltyPoint t) = max (-t) 0 := by
  simp [socPenaltyViolation, penaltyPoint, socLambdaMin, Finset.sup'_const]

theorem penaltyPoint_residual (t : ℝ) :
    socPenaltyResidual id (penaltyPoint t) = |t| := by
  have h : coneProjection (secondOrderCone (EuclideanSpace ℝ (Fin 0))) 0 = 0 :=
    (coneProjection_eq_iff_inner_le_zero _ _ _).mpr ⟨(secondOrderCone _).zero_mem, by simp⟩
  simp [socPenaltyResidual, penaltyPoint, h, WithLp.norm_toLp_fst, Real.norm_eq_abs,
    Finset.sup'_const]

theorem penaltyPoint_solution_iff (μ α t : ℝ) :
    IsPowerPenaltySolution sqrtNegSmoothing id μ α 1 (penaltyPoint t) ↔
      t = α * sqrtNegSmoothing μ t := by
  simp [IsPowerPenaltySolution, penaltyPoint, WithLp.ext_iff]
  rw [socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
  simp [Prod.ext_iff, smul_eq_mul]

theorem penaltyPoint_smoothing : sqrtNegSmoothing (1 / 2) (3 / 4) = 1 / 4 := by
  rw [sqrtNegSmoothing, show (3 / 4 : ℝ) ^ 2 + 4 * (1 / 2) ^ 2 = (5 / 4) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- At positive parameters, the exact scalar equation has a nonzero solution. -/
theorem penaltyPoint_solution :
    IsPowerPenaltySolution sqrtNegSmoothing id (1 / 2) 3 1 (penaltyPoint (3 / 4)) := by
  rw [penaltyPoint_solution_iff, penaltyPoint_smoothing]
  norm_num

/-- Both tests are exactly at the threshold: take the reduction branch, not a stop. -/
theorem penaltyStep_threshold :
    IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) (1 / 2)
      (penaltyPoint (-1 / 2)) (1 / 2) 3 (penaltyPoint (3 / 4)) (1 / 4) 3 := by
  refine ⟨?_, ?_, penaltyPoint_solution⟩
  · norm_num [penaltyPoint_residual]
  · norm_num [penaltyUpdate, penaltyPoint_violation]

/-- A larger violation resets smoothing and doubles the penalty at the next index. -/
theorem penaltyStep_reset :
    IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) (1 / 2)
      (penaltyPoint (-1)) (1 / 2) 3 (penaltyPoint (3 / 4)) (1 / 2) 6 := by
  refine ⟨?_, ?_, penaltyPoint_solution⟩
  · norm_num [penaltyPoint_residual]
  · norm_num [penaltyUpdate, penaltyPoint_violation]

/-- The exact next point does not solve the equation at the increased penalty. -/
theorem penaltyStep_not_updated_alpha :
    ¬ IsPowerPenaltySolution sqrtNegSmoothing id (1 / 2) 6 1 (penaltyPoint (3 / 4)) := by
  rw [penaltyPoint_solution_iff, penaltyPoint_smoothing]
  norm_num

/-- The exact next point does not solve the equation at the reduced smoothing. -/
theorem penaltyStep_not_updated_mu :
    ¬ IsPowerPenaltySolution sqrtNegSmoothing id (1 / 4) 3 1 (penaltyPoint (3 / 4)) := by
  rw [penaltyPoint_solution_iff, sqrtNegSmoothing]
  intro h
  nlinarith [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (3 / 4) ^ 2 + 4 * (1 / 4) ^ 2)]

/-- Above the current residual, the stopping tolerance rules out every step. -/
theorem penaltyStep_stopped :
    ¬ ∃ y μ' α', IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) 1
      (penaltyPoint (-1 / 2)) (1 / 2) 3 y μ' α' := by
  rw [not_exists_isPenaltyStep_iff ⟨_, penaltyPoint_solution⟩, penaltyPoint_residual]
  norm_num

/-- The origin solves the complementarity problem for the identity map. -/
theorem penaltyPoint_zero : socPenaltyResidual id (penaltyPoint 0) = 0 := by
  rw [penaltyPoint_residual, abs_zero]

/-- Even an exact feasible penalty solution can have a positive residual. -/
theorem penaltyPoint_feasible_not_complementary :
    socPenaltyViolation (penaltyPoint (3 / 4)) = 0 ∧
    0 < socPenaltyResidual id (penaltyPoint (3 / 4)) := by
  norm_num [penaltyPoint_violation, penaltyPoint_residual]

/-- Equality at the violation threshold cannot reset the parameters. -/
theorem penaltyStep_no_reset_at_threshold :
    ¬ IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) (1 / 2)
      (penaltyPoint (-1 / 2)) (1 / 2) 3 (penaltyPoint (3 / 4)) (1 / 2) 6 := by
  intro h
  have hupdate := h.2.1
  norm_num [penaltyUpdate, penaltyPoint_violation] at hupdate

/-- Using the next point's zero violation would incorrectly reduce smoothing. -/
theorem penaltyStep_no_reduction_above_threshold :
    ¬ IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) (1 / 2)
      (penaltyPoint (-1)) (1 / 2) 3 (penaltyPoint (3 / 4)) (1 / 4) 3 := by
  intro h
  have hupdate := h.2.1
  norm_num [penaltyUpdate, penaltyPoint_violation] at hupdate

end

end Optimlib.Examples

#print axioms Optimlib.socPenaltyViolation
#print axioms Optimlib.socPenaltyViolation_nonneg
#print axioms Optimlib.socPenaltyViolation_eq_zero_iff
#print axioms Optimlib.socPenaltyResidual
#print axioms Optimlib.socPenaltyResidual_nonneg
#print axioms Optimlib.socPenaltyResidual_eq_zero_iff
#print axioms Optimlib.socPenaltyResidual_lt_iff
#print axioms Optimlib.IsPenaltyStep
#print axioms Optimlib.exists_isPenaltyStep_iff
#print axioms Optimlib.not_exists_isPenaltyStep_iff
#print axioms Optimlib.isPenaltyUpdate_of_forall_isPenaltyStep
#print axioms Optimlib.not_tendsto_both_of_forall_isPenaltyStep
#print axioms Optimlib.Examples.penaltyPoint
#print axioms Optimlib.Examples.penaltyPoint_violation
#print axioms Optimlib.Examples.penaltyPoint_residual
#print axioms Optimlib.Examples.penaltyPoint_solution_iff
#print axioms Optimlib.Examples.penaltyPoint_smoothing
#print axioms Optimlib.Examples.penaltyPoint_solution
#print axioms Optimlib.Examples.penaltyStep_threshold
#print axioms Optimlib.Examples.penaltyStep_reset
#print axioms Optimlib.Examples.penaltyStep_not_updated_alpha
#print axioms Optimlib.Examples.penaltyStep_not_updated_mu
#print axioms Optimlib.Examples.penaltyStep_stopped
#print axioms Optimlib.Examples.penaltyPoint_zero
#print axioms Optimlib.Examples.penaltyPoint_feasible_not_complementary
#print axioms Optimlib.Examples.penaltyStep_no_reset_at_threshold
#print axioms Optimlib.Examples.penaltyStep_no_reduction_above_threshold
