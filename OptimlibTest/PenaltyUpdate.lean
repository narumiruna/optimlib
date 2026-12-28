/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.Examples

/-- Above the threshold, the next smoothing value is the initial one, not the current one. -/
theorem penaltyUpdate_above_threshold :
    penaltyUpdate (1 / 2) 3 (1 / 2) (1 / 4) (1 / 2) (1 / 8) 2 = (1 / 2, 6) := by
  norm_num [penaltyUpdate]

/-- Equality and strict inequality below the threshold both select reduction. -/
theorem penaltyUpdate_at_or_below_threshold :
    penaltyUpdate (1 / 2) 3 (1 / 2) (1 / 4) (1 / 4) (1 / 8) 2 = (1 / 16, 2) ∧
    penaltyUpdate (1 / 2) 3 (1 / 2) (1 / 4) 0 (1 / 8) 2 = (1 / 16, 2) := by
  norm_num [penaltyUpdate]

/-- A test fixed at the threshold gives a vanishing smoothing parameter but no
divergence of the penalty. -/
theorem penaltyUpdate_always_reduce :
    let μ := fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)
    let α := fun _ : ℕ => (1 : ℝ)
    IsPenaltyUpdate μ α (fun _ => 1 / 4) 3 (1 / 2) (1 / 4) ∧
      Tendsto μ atTop (𝓝 0) ∧ ¬ Tendsto α atTop atTop := by
  intro μ α
  have h : IsPenaltyUpdate μ α (fun _ => 1 / 4) 3 (1 / 2) (1 / 4) := by
    intro k
    simp only [μ, α, penaltyUpdate, lt_self_iff_false, ite_false, pow_succ']
  have hμ : 0 < μ 0 := by norm_num [μ]
  have ht := (h.tendsto_mu_zero_iff hμ (by norm_num) (by norm_num)).mpr
    (.of_forall fun _ => le_rfl)
  exact ⟨h, ht, fun ha => h.not_tendsto_both hμ ⟨ht, ha⟩⟩

/-- Repeated strict violations force the penalty to diverge but prevent smoothing
from tending to zero. -/
theorem penaltyUpdate_always_reset :
    let μ := fun _ : ℕ => (1 / 2 : ℝ)
    let α := fun k : ℕ => (3 : ℝ) ^ k
    IsPenaltyUpdate μ α (fun _ => 1 / 2) 3 (1 / 2) (1 / 4) ∧
      Tendsto α atTop atTop ∧ ¬ Tendsto μ atTop (𝓝 0) := by
  intro μ α
  have h : IsPenaltyUpdate μ α (fun _ => 1 / 2) 3 (1 / 2) (1 / 4) := by
    intro k
    norm_num [μ, α, penaltyUpdate, pow_succ']
  have ht := (h.tendsto_alpha_atTop_iff (by norm_num [α]) (by norm_num)).mpr
    (Eventually.of_forall fun _ => by norm_num).frequently
  exact ⟨h, ht, fun hm => h.not_tendsto_both (by norm_num [μ]) ⟨hm, ht⟩⟩

/-- Only the constant-penalty schedule eventually satisfies the capped
threshold. This holds no matter which positive function the estimate gives. -/
theorem penaltyUpdate_coupled_paths {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a) :
    (∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ^ (k + 1) ≤ min (δ 1) (1 / 1)) ∧
      ¬ (∀ᶠ k : ℕ in atTop, (1 / 2 : ℝ) ≤ min (δ (3 ^ k)) (1 / 3 ^ k)) := by
  constructor
  · apply (penaltyUpdate_always_reduce.1.eventually_le_threshold_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ).mpr
    exact .of_forall fun _ => le_rfl
  · intro h
    have hle := (penaltyUpdate_always_reset.1.eventually_le_threshold_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ).mp h
    obtain ⟨_, hbad⟩ := hle.exists
    norm_num at hbad

end Optimlib.Examples

#print axioms Optimlib.penaltyUpdate
#print axioms Optimlib.IsPenaltyUpdate
#print axioms Optimlib.IsPenaltyUpdate.step_of_lt
#print axioms Optimlib.IsPenaltyUpdate.step_of_le
#print axioms Optimlib.IsPenaltyUpdate.mu_pos
#print axioms Optimlib.IsPenaltyUpdate.alpha_pos
#print axioms Optimlib.IsPenaltyUpdate.alpha_lt_succ
#print axioms Optimlib.IsPenaltyUpdate.monotone_alpha
#print axioms Optimlib.IsPenaltyUpdate.tail_of_le
#print axioms Optimlib.IsPenaltyUpdate.eventually_constant_alpha
#print axioms Optimlib.IsPenaltyUpdate.eventually_le_of_tendsto_mu_zero
#print axioms Optimlib.IsPenaltyUpdate.tendsto_mu_zero_iff
#print axioms Optimlib.IsPenaltyUpdate.frequently_reset
#print axioms Optimlib.IsPenaltyUpdate.exists_pow_le_alpha
#print axioms Optimlib.IsPenaltyUpdate.frequently_lt_of_tendsto_alpha_atTop
#print axioms Optimlib.IsPenaltyUpdate.tendsto_alpha_atTop_iff
#print axioms Optimlib.IsPenaltyUpdate.not_tendsto_both
#print axioms Optimlib.IsPenaltyUpdate.eventually_le_threshold_iff
#print axioms Optimlib.Examples.penaltyUpdate_coupled_paths
#print axioms Optimlib.Examples.penaltyUpdate_above_threshold
#print axioms Optimlib.Examples.penaltyUpdate_at_or_below_threshold
#print axioms Optimlib.Examples.penaltyUpdate_always_reduce
#print axioms Optimlib.Examples.penaltyUpdate_always_reset
