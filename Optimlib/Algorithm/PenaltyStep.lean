/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.PenaltyUpdate
public import Optimlib.Algorithm.PowerPenalty
public import Optimlib.Cone.SecondOrder.Complementarity

/-!
Nguyen, Alcantara, Hao and Chen (2025, pp. 50–52), Algorithm 1, equations (19), (20) and (21).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

/-- Equation (18). -/
def socPenaltyViolation (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => max (-socLambdaMin (x i)) 0

theorem socPenaltyViolation_nonneg (x : X) : 0 ≤ socPenaltyViolation x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
  exact le_max_right _ _

variable [∀ i, InnerProductSpace ℝ (E i)]

theorem socPenaltyViolation_eq_zero_iff (x : X) :
    socPenaltyViolation x = 0 ↔ ∀ i, x i ∈ secondOrderCone (E i) := by
  rw [le_antisymm_iff, and_iff_left (socPenaltyViolation_nonneg x)]
  simp [socPenaltyViolation, Finset.sup'_le_iff, socLambdaMin]

variable [∀ i, CompleteSpace (E i)]

/-- Equation (21). -/
def socPenaltyResidual (F : X → X) (x : X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i =>
    ‖x i - coneProjection (secondOrderCone (E i)) (x i - F x i)‖

theorem socPenaltyResidual_nonneg (F : X → X) (x : X) : 0 ≤ socPenaltyResidual F x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
  exact norm_nonneg _

theorem socPenaltyResidual_eq_zero_iff (F : X → X) (x : X) :
    socPenaltyResidual F x = 0 ↔ ∀ i, (x i, F x i) ∈ socComplementaritySet (E i) := by
  rw [le_antisymm_iff, and_iff_left (socPenaltyResidual_nonneg F x)]
  simp only [socPenaltyResidual, Finset.sup'_le_iff, Finset.mem_univ, forall_const,
    norm_le_zero_iff, sub_eq_zero, mem_socComplementaritySet_iff]
  exact forall_congr' fun _ => eq_comm

theorem socPenaltyResidual_lt_iff (F : X → X) (x : X) (ε : ℝ) :
    socPenaltyResidual F x < ε ↔
      ∀ i, ‖x i - coneProjection (secondOrderCone (E i)) (x i - F x i)‖ < ε := by
  simp only [socPenaltyResidual, Finset.sup'_lt_iff, Finset.mem_univ, forall_const]

/-- Algorithm 1, equations (19) and (20). -/
def IsPenaltyStep (φ : ℝ → ℝ → ℝ) (F : X → X) (σ μ₀ c₁ c₂ τ ε : ℝ)
    (x : X) (μ α : ℝ) (y : X) (μ' α' : ℝ) : Prop :=
  ε ≤ socPenaltyResidual F x ∧
  (μ', α') = penaltyUpdate μ₀ c₁ c₂ τ (socPenaltyViolation x) μ α ∧
  IsPowerPenaltySolution φ F μ α σ y

variable {φ : ℝ → ℝ → ℝ} {σ μ₀ c₁ c₂ τ ε : ℝ}

/-- Equation (20). -/
theorem exists_isPenaltyStep_iff {F : X → X} {x : X} {μ α : ℝ} :
    (∃ y μ' α', IsPenaltyStep φ F σ μ₀ c₁ c₂ τ ε x μ α y μ' α') ↔
      ε ≤ socPenaltyResidual F x ∧ ∃ y, IsPowerPenaltySolution φ F μ α σ y := by
  constructor
  · rintro ⟨y, _, _, hε, _, hy⟩
    exact ⟨hε, y, hy⟩
  · rintro ⟨hε, y, hy⟩
    exact ⟨y, _, _, hε, Prod.mk.eta, hy⟩

theorem not_exists_isPenaltyStep_iff {F : X → X} {x : X} {μ α : ℝ}
    (h : ∃ y, IsPowerPenaltySolution φ F μ α σ y) :
    (¬ ∃ y μ' α', IsPenaltyStep φ F σ μ₀ c₁ c₂ τ ε x μ α y μ' α') ↔
      socPenaltyResidual F x < ε := by
  rw [exists_isPenaltyStep_iff, and_iff_left h, not_le]

variable {μ α : ℕ → ℝ}

theorem isPenaltyUpdate_of_forall_isPenaltyStep {F : X → X} {x : ℕ → X}
    (h : ∀ k, IsPenaltyStep φ F σ (μ 0) c₁ c₂ τ ε (x k) (μ k) (α k)
      (x (k + 1)) (μ (k + 1)) (α (k + 1))) :
    IsPenaltyUpdate μ α (fun k => socPenaltyViolation (x k)) c₁ c₂ τ :=
  fun k => (h k).2.1

theorem not_tendsto_both_of_forall_isPenaltyStep {F : X → X} {x : ℕ → X}
    (h : ∀ k, IsPenaltyStep φ F σ (μ 0) c₁ c₂ τ ε (x k) (μ k) (α k)
      (x (k + 1)) (μ (k + 1)) (α (k + 1))) (hμ : 0 < μ 0) :
    ¬ (Tendsto μ atTop (𝓝 0) ∧ Tendsto α atTop atTop) :=
  (isPenaltyUpdate_of_forall_isPenaltyStep h).not_tendsto_both hμ

end Optimlib
