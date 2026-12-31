import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.OriginalPenalty

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "V" => WithLp 2 (ℝ × E)
local notation "X" => PiLp 2 (fun _ : Unit => V)
local notation "ray" => socAxisPoint E

def F (x : X) : X := x + ray 1
def μ (k : ℕ) : ℝ := (1/2 : ℝ) ^ k * (1/4)
def root (u : ℝ) := (-3 + Real.sqrt (1 + 8 * u ^ 2)) / 4
def x : ℕ → X
  | 0 => ray 1
  | k + 1 => ray (root (μ k))

theorem res (t : ℝ) : socPenaltyResidual F (ray t) = |t| := by
  have h (i : Unit) : coneProjection (secondOrderCone E) (-(ray 1 i)) = 0 := by
    rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_neg_mem]
    simp [socAxisPoint]
  simp only [socPenaltyResidual, F, PiLp.add_apply, sub_add_cancel_left, h, sub_zero]
  simp [socAxisPoint, Real.norm_eq_abs, Finset.sup'_const]

theorem vio (t : ℝ) : socPenaltyViolation (ray t) = max (-t) 0 := by
  simp [socPenaltyViolation, socAxisPoint, socLambdaMin, Finset.sup'_const]

theorem facts (k : ℕ) : -(1/2 : ℝ) < root (μ k) ∧ root (μ k) < -(1/4 : ℝ) ∧
    root (μ k) + 1 = sqrtNegSmoothing (μ k) (root (μ k)) := by
  have hμ : 0 < μ k := by unfold μ; positivity
  have hu : μ k ≤ 1/4 := by
    unfold μ
    exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hs := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + 8 * (μ k) ^ 2)
  have hp := Real.sqrt_nonneg (1 + 8 * (μ k) ^ 2)
  have hl : 1 < Real.sqrt (1 + 8 * (μ k) ^ 2) := by nlinarith
  have hh : Real.sqrt (1 + 8 * (μ k) ^ 2) < 2 := by nlinarith
  have ha : -(1/2 : ℝ) < root (μ k) := by unfold root; linarith
  have he : Real.sqrt ((root (μ k)) ^ 2 + 4 * (μ k) ^ 2) = 3 * root (μ k) + 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
    unfold root
    nlinarith only [hs]
  exact ⟨ha, by unfold root; linarith, by unfold sqrtNegSmoothing; rw [he]; ring⟩

theorem solved (k : ℕ) : IsPowerPenaltySolution sqrtNegSmoothing F (μ k) 1 1 (x (k + 1)) := by
  intro i
  rw [x, socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
  simp [F, socAxisPoint, WithLp.ext_iff, (facts k).2.2]

theorem checks (k : ℕ) : socPenaltyViolation (x k) < 1/2 ∧ 1/4 < socPenaltyResidual F (x k) := by
  cases k with
  | zero => norm_num [x, vio, res]
  | succ k =>
    rw [x, vio, res, abs_of_neg (by linarith [(facts k).2.1])]
    exact ⟨max_lt (by linarith [(facts k).1]) (by norm_num), by linarith [(facts k).2.1]⟩

theorem nontermination :
    Continuous F ∧ UniformFixedBlockP F 1 2 ∧
    (∀ i, ((0 : X) i, F 0 i) ∈ socComplementaritySet E) ∧
    (∀ k, 0 < μ k ∧ socPenaltyViolation (x k) < 1/2 ∧ 1/4 < socPenaltyResidual F (x k) ∧
      IsPenaltyStep sqrtNegSmoothing F 1 (1/4) 2 (1/2) (1/2) (1/4)
        (x k) (μ k) 1 (x (k + 1)) (μ (k + 1)) 1) := by
  refine ⟨continuous_id.add continuous_const, ?_, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := uniformFixedBlockP_id (H := fun _ : Unit => V)
    exact ⟨i, fun a b => by simpa [F, add_sub_add_right_eq_sub] using hi a b⟩
  · intro i
    simp [socComplementaritySet, F, socAxisPoint]
  · refine fun k => ⟨by unfold μ; positivity, (checks k).1, (checks k).2, (checks k).2.le, ?_, solved k⟩
    rw [penaltyUpdate, ite_eq_right (checks k).1.not_gt, μ, μ, pow_succ]
    congr 1
    ring

theorem separate_errors :
    socPenaltyViolation (ray 1) = 0 ∧ socPenaltyResidual F (ray 1) = 1 ∧
      ‖penaltyInnerMap F (Real.sqrt 2) 4 (ray 1) ()‖ = 2 := by
  have hs : sqrtNegSmoothing (Real.sqrt 2) 1 = 1 := by
    norm_num [sqrtNegSmoothing, Real.sq_sqrt]
    rw [(Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num : (0 : ℝ) ≤ 3)).mpr
      (by norm_num : (9 : ℝ) = 3 ^ 2)]
    norm_num
  rw [vio, res, penaltyInnerMap_apply, socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
  have he : F (ray 1) () = (2 : ℝ) • ray 1 () := (two_smul ℝ _).symm
  rw [he, show (ray 1 ()).fst = 1 from rfl, hs, Real.rpow_one]
  change _ ∧ _ ∧ ‖(2 : ℝ) • ray 1 () - (4 : ℝ) • ray 1 ()‖ = _
  rw [← sub_smul, norm_smul]
  norm_num [socAxisPoint, Real.norm_eq_abs]

theorem equality_uses_two :
    (PenaltyState.mk (ray (-1/2)) 1 1 1).factor (1/2) = 2 ∧
      (PenaltyState.mk (ray (-1)) 1 1 1).factor (1/2) = 4 := by
  norm_num [PenaltyState.factor, vio]

theorem first_adaptive_step :
    PenaltyState.Step F (1/2) (1/4) ⟨x 0, 1/4, 1, 1⟩ ⟨x 1, 1/8, 2, 1/2⟩ := by
  refine ⟨(checks 0).2.le, ⟨zero_le_one, ?_⟩, ?_⟩
  · intro i
    have h := solved 0 i
    norm_num [μ] at h
    simp [h]
  · norm_num [PenaltyState.update, PenaltyState.factor, x, vio]

theorem initially_done :
    PenaltyState.StopsAt F (1/2) (1/4) (fun _ => ⟨ray 0, 1/4, 1, 1⟩) 0 := by
  simp [PenaltyState.StopsAt, res]

end

end Optimlib.Examples.OriginalPenalty

#print axioms Optimlib.Examples.OriginalPenalty.nontermination
#print axioms Optimlib.Examples.OriginalPenalty.separate_errors
#print axioms Optimlib.Examples.OriginalPenalty.equality_uses_two
#print axioms Optimlib.Examples.OriginalPenalty.first_adaptive_step
#print axioms Optimlib.Examples.OriginalPenalty.initially_done
#print axioms Optimlib.isInexactPowerPenaltySolution_zero_iff
#print axioms Optimlib.sqrtPenalty_scale_iff
#print axioms Optimlib.IsInexactPowerPenaltySolution.sqrt_bound
#print axioms Optimlib.IsPowerPenaltySolution.sqrt_bound
#print axioms Optimlib.tendsto_inexact_sqrtPenalty
#print axioms Optimlib.eventually_socPenaltyResidual_lt
#print axioms Optimlib.PenaltyState.parameter_limits
#print axioms Optimlib.PenaltyState.no_infinite_run
#print axioms Optimlib.PenaltyState.exists_finite_run
#print axioms Optimlib.PenaltyState.stops_of_stronglyMonotone
#print axioms Optimlib.PenaltyState.inner_work_le
