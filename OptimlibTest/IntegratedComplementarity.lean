/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

namespace Optimlib.Examples

section IntegratedComplementarity

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))
local notation "K" => productCone (fun i => secondOrderCone (E i))

/-- For the affine map `x ↦ x - z`, the unique zero of the sum of merit
functions is the projection. Exact power penalty solutions approximate this
same point when the smoothing parameter meets the penalty-dependent threshold. -/
theorem projection_merit_and_powerPenalty (z : X) {σ : ℝ} (hσ : 0 < σ) :
    let p := coneProjection K z
    (∀ x : X, (∑ i, socFBMerit (x i) ((x - z) i)) = 0 ↔ x = p) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℝ} {x : X}, 0 < μ → 0 < α → μ ≤ δ α →
        IsPowerPenaltySolution sqrtNegSmoothing (fun y => y - z) μ α σ x →
        ‖p - x‖ ≤ C / α ^ (1 / (2 * σ)) := by
  intro p
  have hcomp (x : X) : (∀ i, (x i, (x - z) i) ∈ socComplementaritySet (E i)) ↔ x = p := by
    simp only [mem_socComplementaritySet_iff, PiLp.sub_apply, sub_sub_cancel]
    constructor
    · exact fun h => PiLp.ext fun i => by simpa [p] using (h i).symm
    · rintro rfl i
      simp [p]
  have hp : UniformBlockP (fun x : X => x - z) (Fintype.card ι : ℝ)⁻¹ 2 := by
    intro x y
    obtain ⟨i, hi⟩ := (uniformBlockP_id (H := fun i => WithLp 2 (ℝ × E i))) x y
    exact ⟨i, by simpa [sub_sub_sub_cancel_right] using hi⟩
  constructor
  · exact fun x => (sum_socFBMerit_eq_zero_iff (fun i => x i) (fun i => (x - z) i)).trans (hcomp x)
  · exact exists_powerPenalty_rate isNegSmoothing_sqrtNegSmoothing antitone_sqrtNegSmoothing
      (continuous_id.sub continuous_const) hp (by positivity) one_lt_two hσ ((hcomp p).mpr rfl)

end IntegratedComplementarity

end Optimlib.Examples

#print axioms Optimlib.Examples.projection_merit_and_powerPenalty
