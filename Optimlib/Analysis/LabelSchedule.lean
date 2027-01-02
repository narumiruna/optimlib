module

public import Optimlib.Analysis.LabelInterval
public import Optimlib.Analysis.LabelTolerance
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ProfileRecord

open Finset Module Real RationalSubspace PenalizedMinimizer

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
  {v : EuclideanSpace ℝ ι} {A T m : ℕ} {W R B H z p K : ℝ} {F G : ℕ → ℝ}

structure LabelSchedule (W R B H p : ℝ) (A : ℕ) (F : ℕ → ℝ)
    (b : Basis κ ℤ (integerLattice E)) (θ : κ → ℝ) : Prop where
  small : ∀ {η : ℝ}, RecordGrid.Bounds A (finrank ℝ E) B H (cost W E) η F →
    ∀ i ∈ Ioc 0 (RecordGrid.stages η), ∀ P : κ → ι, LabelBound b P θ W
      (10 * (R ^ RecordGrid.step A η) ^ (40 - (RecordGrid.scale A η i : ℝ)))
      (RecordGrid.fraction η i)
  power : ∀ {L : ℕ} {u : ℕ → ℝ}, PowerGrid.Bounds A L p (cost W E) u F →
    ∀ i ∈ Ioc 0 L, ∀ P : κ → ι, LabelBound b P θ W
      (10 * R ^ (40 - PowerGrid.scale A L u i)) (PowerGrid.fraction p u i)

theorem Scheduled.exists_coordinates (h : Scheduled W R B H z p K T A F G v E)
    (b : Basis κ ℤ (integerLattice E)) :
    ∃ θ : κ → ℝ, ‖v - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ (R ^ (A - 1))⁻¹ := by
  obtain ⟨x, hx, hdist⟩ := HeightRange.approximates_iff_distance_le.mpr h.approx
  rw [← h.choice.1.1.span_basis b, Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨θ, rfl⟩ := hx
  exact ⟨θ, hdist⟩

theorem Scheduled.labelSchedule (h : Scheduled W R B H z p K T A F G v E)
    (hm : 1 ≤ m) (hK : K ≤ 0.001 * (m : ℝ)) (hp : 0 < p)
    (hW : 4 * (m : ℝ) ≤ W ^ (0.005 : ℝ)) (hW' : 10 ≤ W) (hr : W ^ m ≤ R)
    (hf : ∀ t, F t ≤ ApproximationProfile.F W R v t)
    (b : Basis κ ℤ (integerLattice E)) (θ : κ → ℝ)
    (hθ : ‖v - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ (R ^ (A - 1))⁻¹) :
    LabelSchedule W R B H p A F b θ := by
  have hW₁ : 1 < W := by linarith only [hW']
  have hR := zero_lt_one.trans_le ((one_le_pow₀ hW₁.le).trans hr)
  have he : (finrank ℝ E : ℝ) ≤ m := by
    linarith only [h.cost_lower, h.cost_upper, hK, Nat.cast_nonneg (α := ℝ) m]
  have he' : finrank ℝ E ≤ m := Nat.cast_le.mp he
  have hD := one_le_height E
  have hd : height E ≤ W ^ (0.002 * (m : ℝ)) := by
    apply (logb_le_iff_le_rpow hW₁ (zero_lt_one.trans_le hD)).mp
    have hc := h.cost_upper
    unfold cost at hc
    linarith only [hc, hK, Nat.cast_nonneg (α := ℝ) (finrank ℝ E)]
  have hs : 4 * (finrank ℝ E : ℝ) ≤ W ^ (0.005 : ℝ) := by linarith only [he, hW]
  have hfit := mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg (α := ℝ) (finrank ℝ E))
  constructor
  · intro η grid i hi P
    obtain ⟨hδ, ht⟩ := small_tolerance hm he' hW hW' hD hd hr grid hi
    refine labelBound_of_cost h.choice.1.1 b P θ hW₁ hR h.rank_pos hs (hfit.trans hδ)
      ht ?_ ((grid.stage i hi).forward_cost.trans_le (hf _))
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (mem_Ioc.mp hi).2) (Nat.cast_nonneg _)
  · intro L u grid i hi P
    obtain ⟨hδ, ht⟩ := power_tolerance hm he' hW hW' hD hd hr grid hi
    refine labelBound_of_cost h.choice.1.1 b P θ hW₁ hR h.rank_pos hs (hfit.trans hδ)
      ht ?_ ((grid.stage i hi).forward_cost.trans_le (hf _))
    have hi' := (mem_Ioc.mp hi).2
    exact rpow_le_one (grid.grid.nonneg hi') (grid.grid.le_one hi') (by positivity)

end Optimlib.ProfileRecord
