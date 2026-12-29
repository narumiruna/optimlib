/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

open scoped RealInnerProductSpace

section PowerPenaltyBound

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "Line" => PiLp 2 (fun _ : Fin 1 => WithLp 2 (ℝ × Ray))
local notation "TwoRays" => PiLp 2 (fun _ : Fin 2 => WithLp 2 (ℝ × Ray))
local notation "halfStep" =>
  (WithLp.toLp 2 (fun _ : Fin 1 => WithLp.toLp 2 ((1 / 2 : ℝ), (0 : Ray))) : Line)

/-- At index zero, the exact scalar step has positive smoothing less than one. -/
theorem powerPenalty_exact_half :
    IsPowerPenaltySolution sqrtNegSmoothing id (Real.sqrt 2 / 2) 1 1 halfStep := by
  intro i
  rw [one_smul, socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
  norm_num [sqrtNegSmoothing, div_pow, Real.sq_sqrt]
  norm_num [Real.sqrt_eq_rpow]

/-- Equation (20) uses the old penalty. Doubling it at the next index invalidates
the same step, even if the smoothing is reset to its initial value. -/
theorem powerPenalty_wrong_index :
    let α : ℕ → ℝ := fun k => 2 ^ k
    ¬ IsPowerPenaltySolution sqrtNegSmoothing id (Real.sqrt 2 / 2) (α 1) 1 halfStep := by
  intro α h
  have he := powerPenalty_exact_half 0
  rw [one_smul] at he
  have ht := h 0
  rw [← he] at ht
  have heq := congrArg WithLp.fst ht
  norm_num [α] at heq

/-- For two scalar blocks and power one, a bound on the image gives the same
feasibility shift for both blocks. -/
theorem powerPenalty_two_rays
    {F : TwoRays → TwoRays} {x : TwoRays} {μ α r : ℝ}
    (hx : IsPowerPenaltySolution sqrtNegSmoothing F μ α 1 x) (hμ : 0 < μ) (hα : 0 < α)
    (hr : 2 * ‖F x‖ < α * r) (i : Fin 2) :
    F x i ∈ secondOrderCone Ray ∧ ⟪x i, F x i⟫ ≤ ‖x‖ * (α * μ) ∧
      x i + r • socUnit Ray ∈ secondOrderCone Ray := by
  have hφ := isNegSmoothing_sqrtNegSmoothing
  have ha := antitone_sqrtNegSmoothing μ hμ
  refine ⟨hx.mem hφ hμ hα i, ?_, hx.shift_mem hφ ha hμ hα one_pos ?_ i⟩
  · simpa only [Real.rpow_one, sqrtNegSmoothing_zero μ hμ] using hx.inner_le hφ ha hμ hα one_pos i
  · rw [Real.rpow_one]
    refine hr.trans_le (mul_le_mul_of_nonneg_left ?_ hα.le)
    simpa only [neg_neg] using (le_max_left _ _).trans (sqrtNegSmoothing_bounds μ hμ (-r)).1

/-- A single bound works for the whole family of small scalar subproblems. -/
theorem powerPenalty_uniform_line :
    ∃ M : ℝ, 0 < M ∧ ∀ {μ α : ℝ} {x : Line}, IsPowerPenaltySolution sqrtNegSmoothing id μ α 1 x →
      0 < μ → 0 < α → α * μ ≤ 1 → ‖x‖ ≤ M := by
  have hp : UniformFixedBlockP (id : Line → Line) 1 2 := uniformFixedBlockP_id
  obtain ⟨M, hM, hb⟩ := exists_powerPenalty_bound isNegSmoothing_sqrtNegSmoothing
    continuous_id hp.uniformBlockP one_pos one_lt_two one_pos
  refine ⟨M, hM, ?_⟩
  intro μ α x hx hμ hα hsmall
  exact (hb hx (antitone_sqrtNegSmoothing μ hμ) hμ hα
    (by rwa [Real.rpow_one, sqrtNegSmoothing_zero μ hμ])).1

/-- With power one half, the same constant controls both negative parts of
a translated identity problem on two rays, at rate `1 / α²`. -/
theorem powerPenalty_shifted_rays (b : TwoRays) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℝ} {x : TwoRays}, 0 < μ → 0 < α → μ ≤ δ α →
        IsPowerPenaltySolution sqrtNegSmoothing (fun y => y + b) μ α (1 / 2) x →
        ∀ i, ‖socSpectralMap (sqrtNegSmoothing μ) (x i)‖ ≤ C / α ^ 2 ∧
          ‖socNegPart (x i)‖ ≤ C / α ^ 2 := by
  have hp : UniformBlockP (fun x : TwoRays => x + b) (Fintype.card (Fin 2) : ℝ)⁻¹ 2 := by
    intro x y
    simpa only [PiLp.add_apply, add_sub_add_right_eq_sub, id_eq] using
      (uniformBlockP_id (H := fun _ : Fin 2 => WithLp 2 (ℝ × Ray))) x y
  obtain ⟨C, hC, δ, hδ, rate⟩ := exists_powerPenalty_block_bounds
    isNegSmoothing_sqrtNegSmoothing antitone_sqrtNegSmoothing (continuous_id.add continuous_const)
    hp (by positivity) one_lt_two (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨C, hC, δ, hδ, ?_⟩
  intro μ α x hμ hα hsmall hx i
  obtain ⟨h₁, h₂, _⟩ := rate hμ hα hsmall hx i
  norm_num [Real.rpow_two] at h₁ h₂
  exact ⟨h₁, h₂⟩

end PowerPenaltyBound

end Optimlib.Examples

#print axioms Optimlib.IsPowerPenaltySolution
#print axioms Optimlib.IsPowerPenaltySolution.mem
#print axioms Optimlib.IsPowerPenaltySolution.inner_le
#print axioms Optimlib.IsPowerPenaltySolution.min_le
#print axioms Optimlib.IsPowerPenaltySolution.shift_mem
#print axioms Optimlib.exists_powerPenalty_bound
#print axioms Optimlib.exists_powerPenalty_block_bounds
#print axioms Optimlib.exists_powerPenalty_rate
#print axioms Optimlib.tendsto_of_powerPenalty_rate
#print axioms Optimlib.exists_powerPenalty_convergence
#print axioms Optimlib.Examples.powerPenalty_exact_half
#print axioms Optimlib.Examples.powerPenalty_wrong_index
#print axioms Optimlib.Examples.powerPenalty_two_rays
#print axioms Optimlib.Examples.powerPenalty_uniform_line
#print axioms Optimlib.Examples.powerPenalty_shifted_rays
