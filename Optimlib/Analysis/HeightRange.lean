module

public import Optimlib.Analysis.PenalizedMinimizer
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.HeightRange

open Module RationalSubspace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def Approximates (τ : ℝ) (v : EuclideanSpace ℝ ι) (E : Submodule ℝ (ι → ℝ)) : Prop :=
  ∃ z ∈ E, ‖v - WithLp.toLp 2 z‖ ≤ τ

theorem approximates_iff_distance_le {τ : ℝ} {v : EuclideanSpace ℝ ι}
    {E : Submodule ℝ (ι → ℝ)} :
    Approximates τ v E ↔ PenalizedMinimizer.distance v E ≤ τ := by
  unfold PenalizedMinimizer.distance
  constructor
  · rintro ⟨z, hz, h⟩
    refine (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hz)).trans ?_
    rwa [dist_eq_norm]
  · intro h
    have hclosed : IsClosed (WithLp.toLp 2 '' (E : Set (ι → ℝ))) :=
      (EuclideanSpace.equiv ι ℝ).symm.toHomeomorph.isClosed_image.mpr
        E.isClosed_of_finiteDimensional
    obtain ⟨_, ⟨z, hz, rfl⟩, he⟩ := hclosed.exists_infDist_eq_dist
      (Set.Nonempty.image _ ⟨0, E.zero_mem⟩) v
    exact ⟨z, hz, by rwa [he, dist_eq_norm] at h⟩

def HasLowHeight (W τ : ℝ) (m : ℕ) (v : EuclideanSpace ℝ ι) : Prop :=
  ∃ E, IsRational E ∧ Approximates τ v E ∧ 1 ≤ finrank ℝ E ∧ finrank ℝ E < m ∧
    (finrank ℝ E : ℝ) + Fintype.card ι * Real.logb W (height E) ≤ (m : ℝ) / 2

def HasHighCost (W τ : ℝ) (m : ℕ) (v : EuclideanSpace ℝ ι) : Prop :=
  ∀ E, IsRational E → PenalizedMinimizer.cost W E < 0.001 * m → ¬ Approximates τ v E

def InRemainingRange (W τ : ℝ) (m : ℕ) (v : EuclideanSpace ℝ ι) : Prop :=
  ∃ E, IsRational E ∧ Approximates τ v E ∧ 1 ≤ finrank ℝ E ∧
    (finrank ℝ E : ℝ) < (m : ℝ) / 30 ∧
    ((m : ℝ) / 2 - finrank ℝ E) / Fintype.card ι < Real.logb W (height E) ∧
    Real.logb W (height E) < 0.001 * m - 0.03 * finrank ℝ E

variable {W τ : ℝ}

theorem remaining_range {m : ℕ} {v : EuclideanSpace ℝ ι} (hW : 1 < W) (hv : τ < ‖v‖)
    (hlow : ¬ HasLowHeight W τ m v) (hhigh : ¬ HasHighCost W τ m v) :
    InRemainingRange W τ m v := by
  simp only [HasHighCost, not_forall, not_not] at hhigh
  obtain ⟨E, hE, hcost, happ⟩ := hhigh
  have hs : 1 ≤ finrank ℝ E := by
    refine Nat.one_le_iff_ne_zero.mpr fun h => ?_
    obtain ⟨z, hz, hdist⟩ := happ
    rw [Submodule.finrank_eq_zero.mp h, Submodule.mem_bot] at hz
    rw [hz, WithLp.toLp_zero, sub_zero] at hdist
    exact hv.not_ge hdist
  unfold PenalizedMinimizer.cost at hcost
  have hsmall : (finrank ℝ E : ℝ) < (m : ℝ) / 30 := by
    linarith only [hcost, Real.logb_nonneg hW (one_le_height E)]
  refine ⟨E, hE, happ, hs, hsmall, ?_, lt_sub_iff_add_lt.mpr hcost⟩
  have hsm : finrank ℝ E < m := Nat.cast_lt.mp
    (hsmall.trans_le (div_le_self (Nat.cast_nonneg m) (by norm_num)))
  have hp : (0 : ℝ) < Fintype.card ι :=
    Nat.cast_pos.mpr (hs.trans (E.finrank_le.trans_eq (finrank_pi ℝ)))
  rw [div_lt_iff₀ hp, sub_lt_iff_lt_add, mul_comm, add_comm]
  exact lt_of_not_ge fun h => hlow ⟨E, hE, happ, hs, hsm, h⟩

theorem remaining_range_of_pairs {S : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)}
    (hW : 1 < W) (hnorm : ∀ q ∈ S, τ < ‖q.1‖ ∧ τ < ‖q.2‖)
    (hlow : ¬ ∃ q ∈ S, HasLowHeight W τ (Fintype.card ι) q.1 ∨
      HasLowHeight W τ (Fintype.card ι) q.2)
    (hhigh : ¬ ∃ q ∈ S, HasHighCost W τ (Fintype.card ι) q.1 ∧
      HasHighCost W τ (Fintype.card ι) q.2) :
    ∀ q ∈ S, InRemainingRange W τ (Fintype.card ι) q.1 ∨
      InRemainingRange W τ (Fintype.card ι) q.2 := by
  intro q hq
  obtain ⟨hx, hy⟩ := hnorm q hq
  apply Or.imp (remaining_range hW hx fun h => hlow ⟨q, hq, .inl h⟩)
    (remaining_range hW hy fun h => hlow ⟨q, hq, .inr h⟩)
  exact not_and_or.mp fun h => hhigh ⟨q, hq, h⟩

end Optimlib.HeightRange
