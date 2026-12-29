/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.UniformBlock
public import Optimlib.Cone.SecondOrder.PowerPenalty

/-!
# Exact solutions of the smoothing power penalty equation

For equation (10) of Nguyen, Alcantara, Hao and Chen (2025, §3.1), we bound exact
solutions and their images uniformly in `μ` and `α` when `α * φ μ 0 ^ σ ≤ 1`.
We use antitone smoothing values, as in the proof on p. 46, not an antitone
derivative. The witness block may depend on the pair of points; a fixed witness
as in Definition 3.1 suffices by `UniformFixedBlockP.uniformBlockP`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

/-- The exact block equations (10), with parameter restrictions stated separately. -/
def IsPowerPenaltySolution (φ : ℝ → ℝ → ℝ) (F : X → X) (μ α σ : ℝ) (x : X) : Prop :=
  ∀ i, F x i = α • socPowerPenalty φ μ σ (x i)

variable {φ : ℝ → ℝ → ℝ} {μ α σ ξ ρ : ℝ}

omit [Fintype ι] in
/-- An exact solution satisfies the cone constraint on the image. -/
theorem IsPowerPenaltySolution.mem {F : X → X} {x : X} (hx : IsPowerPenaltySolution φ F μ α σ x)
    (hφ : IsNegSmoothing φ) (hμ : 0 < μ) (hα : 0 < α) (i : ι) :
    F x i ∈ secondOrderCone (E i) := by
  rw [hx i]
  exact (secondOrderCone (E i)).smul_mem (socPowerPenalty_mem hφ hμ σ (x i)) hα.le

/-- The smoothing value at zero bounds each block pairing from above. -/
theorem IsPowerPenaltySolution.inner_le {F : X → X} {x : X}
    (hx : IsPowerPenaltySolution φ F μ α σ x)
    (hφ : IsNegSmoothing φ) (ha : Antitone (φ μ)) (hμ : 0 < μ) (hα : 0 < α)
    (hσ : 0 < σ) (i : ι) : ⟪x i, F x i⟫ ≤ ‖x‖ * (α * φ μ 0 ^ σ) := by
  rw [hx i, real_inner_smul_right, mul_left_comm ‖x‖]
  exact mul_le_mul_of_nonneg_left ((inner_socPowerPenalty_le hφ ha hμ hσ (x i)).trans
    (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i)
      (Real.rpow_nonneg (hφ.positive μ hμ 0).le σ))) hα.le

/-- The exact equation controls the penalty at the smaller eigenvalue in
each block by the norm of the whole image. -/
theorem IsPowerPenaltySolution.min_le {F : X → X} {x : X}
    (hx : IsPowerPenaltySolution φ F μ α σ x)
    (hφ : IsNegSmoothing φ) (hμ : 0 < μ) (hα : 0 < α) (i : ι) :
    α * φ μ (socLambdaMin (x i)) ^ σ ≤ 2 * ‖F x‖ := by
  calc
    α * φ μ (socLambdaMin (x i)) ^ σ ≤ α * (2 * ‖socPowerPenalty φ μ σ (x i)‖) :=
      mul_le_mul_of_nonneg_left (socPowerPenalty_min_le hφ hμ σ (x i)) hα.le
    _ = 2 * ‖F x i‖ := by rw [hx i, norm_smul, Real.norm_of_nonneg hα.le, mul_left_comm]
    _ ≤ 2 * ‖F x‖ := mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (F x) i) two_pos.le

/-- If the penalty at `-r` dominates the image norm, shifting the scalar coordinate
by `r` makes every block feasible. -/
theorem IsPowerPenaltySolution.shift_mem {F : X → X} {x : X}
    (hx : IsPowerPenaltySolution φ F μ α σ x)
    (hφ : IsNegSmoothing φ) (ha : Antitone (φ μ)) (hμ : 0 < μ) (hα : 0 < α)
    (hσ : 0 < σ) {r : ℝ} (hsmall : 2 * ‖F x‖ < α * φ μ (-r) ^ σ) (i : ι) :
    x i + r • socUnit (E i) ∈ secondOrderCone (E i) := by
  have hl : -r ≤ socLambdaMin (x i) := by
    by_contra! h
    apply hsmall.not_ge
    calc
      α * φ μ (-r) ^ σ ≤ α * φ μ (socLambdaMin (x i)) ^ σ :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hφ.positive μ hμ _).le (ha h.le) hσ.le) hα.le
      _ ≤ 2 * ‖F x‖ := hx.min_le hφ hμ hα i
  change -r ≤ (x i).fst - ‖(x i).snd‖ at hl
  simp [socUnit]
  linarith only [hl]

/-- The radius in Proposition 3.3 needs no continuity assumption on `F`. -/
private theorem IsPowerPenaltySolution.norm_le {F : X → X} {x : X}
    (hx : IsPowerPenaltySolution φ F μ α σ x)
    (hφ : IsNegSmoothing φ) (ha : Antitone (φ μ)) (hμ : 0 < μ) (hα : 0 < α)
    (hσ : 0 < σ) (hp : UniformBlockP F ρ ξ) (hρ : 0 < ρ) (hξ : 1 < ξ)
    (hsmall : α * φ μ 0 ^ σ ≤ 1) : ‖x‖ ≤ ((1 + ‖F 0‖) / ρ) ^ (ξ - 1)⁻¹ := by
  rcases (norm_nonneg x).eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  obtain ⟨i, hi⟩ := hp x 0
  rw [sub_zero, PiLp.zero_apply, sub_zero, inner_sub_right, sub_eq_add_neg] at hi
  rw [Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity) (sub_pos.mpr hξ),
    Real.rpow_sub_one hpos.ne', div_le_div_iff₀ hpos hρ, mul_comm _ ρ, mul_comm _ ‖x‖, mul_add]
  refine hi.trans (add_le_add ((hx.inner_le hφ ha hμ hα hσ i).trans
    (mul_le_mul_of_nonneg_left hsmall (norm_nonneg _))) ?_)
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
    (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le (F 0) i)
      (norm_nonneg _) (norm_nonneg _)))

/-- A common bound for exact solutions and their images, independent of both
parameters under the stated smallness condition (Propositions 3.3–3.4). -/
theorem exists_powerPenalty_bound [∀ i, FiniteDimensional ℝ (E i)] {F : X → X}
    (hφ : IsNegSmoothing φ) (hF : Continuous F) (hp : UniformBlockP F ρ ξ)
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {μ α : ℝ} {x : X}, IsPowerPenaltySolution φ F μ α σ x →
      Antitone (φ μ) → 0 < μ → 0 < α → α * φ μ 0 ^ σ ≤ 1 → ‖x‖ ≤ M ∧ ‖F x‖ ≤ M := by
  let R := ((1 + ‖F 0‖) / ρ) ^ (ξ - 1)⁻¹
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨max R C, hR.trans_le (le_max_left _ _), ?_⟩
  intro μ α x hx ha hμ hα hsmall
  have h := hx.norm_le hφ ha hμ hα hσ hp hρ hξ hsmall
  exact ⟨h.trans (le_max_left _ _), (hC x (by rwa [Metric.mem_closedBall, dist_zero_right])).trans
    (le_max_right _ _)⟩

end Optimlib
