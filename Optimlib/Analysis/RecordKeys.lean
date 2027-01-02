module

public import Optimlib.Analysis.RecordSchedule
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.ProfileRecord

open Module Real Finset RationalSubspace PenalizedMinimizer

variable {ι : Type*} [Fintype ι]

def keys (m T : ℕ) (W K : ℝ) : Finset (ℕ × ℕ × ℕ) :=
  Ioc 0 T ×ˢ Ico 1 m ×ˢ Ioc 0 ⌊W ^ (4 * K)⌋₊

def key (A : ℕ) (E : Submodule ℝ (ι → ℝ)) : ℕ × ℕ × ℕ :=
  (A, finrank ℝ E, ⌊height E ^ 2⌋₊)

theorem key_height_sq (A : ℕ) (E : Submodule ℝ (ι → ℝ)) :
    ((key A E).2.2 : ℝ) = height E ^ 2 := by
  change (⌊height E ^ 2⌋₊ : ℝ) = height E ^ 2
  rw [natCast_floor_eq_intCast_floor (sq_nonneg _), height_sq (finBasis ℤ (integerLattice E)),
    Int.floor_intCast]

theorem key_cost (W : ℝ) (A : ℕ) (E : Submodule ℝ (ι → ℝ)) :
    cost W E = logb W ((key A E).2.2 : ℝ) / 2 + 0.03 * ((key A E).2.1 : ℝ) := by
  rw [key_height_sq, logb_pow, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero]
  rfl

variable {W R B H z p K : ℝ} {m T A : ℕ} {F G : ℕ → ℝ} {v : EuclideanSpace ℝ ι}
  {E : Submodule ℝ (ι → ℝ)}

theorem Scheduled.key_mem (h : Scheduled W R B H z p K T A F G v E)
    (hW : 1 < W) (hK : K ≤ 0.001 * m) : key A E ∈ keys m T W K := by
  have he : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr h.rank_pos
  have hem : (finrank ℝ E : ℝ) < m := by
    linarith only [he, h.cost_lower, h.cost_upper, hK]
  have hd : 1 ≤ height E ^ 2 := one_le_pow₀ (one_le_height E)
  rw [keys, key, mem_product, mem_product, mem_Ico]
  refine ⟨h.mem, ⟨h.rank_pos, Nat.cast_lt.mp hem⟩,
    mem_Ioc.mpr ⟨Nat.floor_pos.mpr hd, Nat.floor_mono ?_⟩⟩
  apply (logb_le_iff_le_rpow hW (zero_lt_one.trans_le hd)).mp
  rw [logb_pow, Nat.cast_ofNat]
  have hc := h.cost_upper
  unfold cost at hc
  linarith only [he, hc]

theorem keys_card (m T : ℕ) (W K : ℝ) (hW : 0 ≤ W) :
    ((keys m T W K).card : ℝ) ≤ (T : ℝ) * m * W ^ (4 * K) := by
  simp only [keys, card_product, Nat.card_Ioc, Nat.card_Ico, Nat.sub_zero, Nat.cast_mul, mul_assoc]
  gcongr
  · exact Nat.sub_le _ _
  · exact Nat.floor_le (rpow_nonneg hW _)

end Optimlib.ProfileRecord
