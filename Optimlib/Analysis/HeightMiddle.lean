module

public import Optimlib.Analysis.HeightRange
public import Optimlib.Analysis.ProfileRecord

@[expose] public section

set_option autoImplicit false

namespace Optimlib.HeightRange

open Module PenalizedMinimizer ProfileRecord RationalSubspace Real

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {W : ℝ}

/-- Tang and Lim, arXiv:2612.27844, (44). -/
theorem height_cost_cancellation (hW : 1 < W) (E : Submodule ℝ (ι → ℝ)) :
    height E ^ Fintype.card ι * W ^ (-(cost W E * Fintype.card ι)) =
      W ^ (-(0.03 * (finrank ℝ E : ℝ) * Fintype.card ι)) := by
  have hw := zero_lt_one.trans hW
  have hd := zero_lt_one.trans_le (one_le_height E)
  rw [cost, add_mul, neg_add, rpow_add hw, rpow_neg hw.le, rpow_mul_natCast hw.le,
    rpow_logb hw hW.ne' hd, mul_inv_cancel_left₀ (pow_ne_zero _ hd.ne')]

private theorem le_F_of_high_cost {R : ℝ} {m T : ℕ} {v : EuclideanSpace ℝ ι}
    (hW : 1 < W) (hR : 0 < R) (h : HasHighCost W (R ^ T)⁻¹ m v) :
    0.001 * m ≤ ApproximationProfile.F W R v T := by
  obtain ⟨E, hE, he⟩ := ApproximationProfile.F_attained hW hR v T
  rw [he]
  exact le_of_not_gt fun hlt => h E hE.1.1 hlt (approximates_iff_distance_le.mpr hE.1.2)

theorem remaining_range_of_budget {R ξ K : ℝ} {T : ℕ}
    {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hW : 1 < W) (hR : 0 < R) (hξ : ξ ≤ 0.001)
    (hnorm : ∀ q ∈ S, (R ^ T)⁻¹ < ‖q.1‖ ∧ (R ^ T)⁻¹ < ‖q.2‖)
    (hlow : ¬ ∃ q ∈ S, HasLowHeight W (R ^ T)⁻¹ (Fintype.card ι) q.1 ∨
      HasLowHeight W (R ^ T)⁻¹ (Fintype.card ι) q.2)
    (hbudget : ¬ ∃ q ∈ S, let F := jointF W R q.1 q.2
      ξ * Fintype.card ι ≤ F T ∨ F T ≤ K ∨
        ∃ a : ℕ, 400 ≤ a ∧ a ≤ T ∧ F a - F (a / 2 - 41) ≤ 0.01) :
    ∀ q ∈ S, let F := jointF W R q.1 q.2
      (InRemainingRange W (R ^ T)⁻¹ (Fintype.card ι) q.1 ∨
        InRemainingRange W (R ^ T)⁻¹ (Fintype.card ι) q.2) ∧
      K < F T ∧ F T < ξ * Fintype.card ι ∧
      ∀ a : ℕ, 400 ≤ a → a ≤ T → 0.01 < F a - F (a / 2 - 41) := by
  have hmid := remaining_range_of_pairs hW hnorm hlow fun ⟨q, hq, hx, hy⟩ =>
    hbudget ⟨q, hq, .inl ((mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _)).trans
      (le_min (le_F_of_high_cost hW hR hx) (le_F_of_high_cost hW hR hy)))⟩
  intro q hq
  exact ⟨hmid q hq, lt_of_not_ge fun h => hbudget ⟨q, hq, .inr (.inl h)⟩,
    lt_of_not_ge fun h => hbudget ⟨q, hq, .inl h⟩,
    fun a ha ht => lt_of_not_ge fun h => hbudget ⟨q, hq, .inr (.inr ⟨a, ha, ht, h⟩)⟩⟩

end Optimlib.HeightRange
