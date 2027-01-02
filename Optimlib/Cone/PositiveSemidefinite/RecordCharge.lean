module

public import Optimlib.Analysis.RecordLength
public import Optimlib.Cone.PositiveSemidefinite.CoefficientBudget
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.DenseSDP

open Module Real RecordGrid RecordPrecision

variable {n m ℓ A : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)

theorem record_matrixWeight_le (ℓ : ℕ) (hp : Parameters m B C ξ) :
    (∑ i, P.matrixWeight (bits m (P.inputBits .full ℓ) C) i) ≤ m / (3 * C * log (log m)) := by
  have hH := zero_lt_two.trans_le hp.loglog
  rw [bits, mul_comm (3 * C), ← div_div]
  exact P.sum_matrixWeight_le_of_ceil ℓ (div_pos (Nat.cast_pos.mpr (NeZero.pos m)) hH)
    (zero_lt_one.trans_le hp.base)

theorem record_small_charge {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ} (hp : Parameters m B C ξ)
    (hrec : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hsmall : (finrank ℝ E : ℝ) < log m / log (log m)) :
    let H := log (log m)
    let e := finrank ℝ E
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let δ := width e H β
    let t := step A δ
    let L := stages δ
    let r := bits m (P.inputBits .full ℓ) C
    let k := P.largeMatrixCount (r * t) 0
    (k : ℝ) ≤ m / (3 * C * H * t) ∧
      (k : ℝ) * (β + 1) ≤ 30000000 * (e : ℝ) * m / (C * B) ∧
      ((e : ℝ) + 1 + k) * L ≤ 400 * (e : ℝ) * m := by
  intro H e β δ t L r k
  have hH : 0 < H := zero_lt_two.trans_le hp.loglog
  have hC := zero_lt_one.trans_le hp.base
  have hB : 0 < B := by linarith only [hp.budget]
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast hrec.rank_pos
  have hg := hrec.small hsmall
  have ht : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t from hg.step_pos)
  have ht₀ := zero_lt_one.trans_le ht
  have hk : (k : ℝ) ≤ m / (3 * C * H * t) :=
    P.largeMatrixCount_mul_le_of_scale hC hH hg.step_pos (P.record_bounds ℓ hp).bits_scale
  have hkt := (le_div_iff₀ (by positivity)).mp hk
  refine ⟨hk, ?_, ?_⟩
  · have hβ : β + 1 ≤ 45 * β := by linarith only [he, hrec.cost_lower]
    have hcost := (div_le_div_iff₀ ht₀ hB).mp hg.step_cost
    rw [le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hH).mp
    linarith only [mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ k * (C * B * H)),
      mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ k * C * H),
      mul_le_mul_of_nonneg_left hkt (by positivity : 0 ≤ (e : ℝ) * H)]
  · have heH : (e : ℝ) * H ≤ m :=
      ((lt_div_iff₀ hH).mp hsmall).le.trans (log_le_self (Nat.cast_nonneg m))
    have hkH : (k : ℝ) * (3 * H) ≤ m := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) hkt
      exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base)
        hH.le).trans (le_mul_of_one_le_right (by positivity) ht)
    refine (mul_le_mul_of_nonneg_left hg.stages_rank (by positivity : 0 ≤ (e : ℝ) + 1 + k)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left heH (Nat.cast_nonneg e),
      mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (e : ℝ) * H),
      mul_le_mul_of_nonneg_right hkH (Nat.cast_nonneg e), show 0 ≤ (e : ℝ) * m by positivity]

theorem record_large_charge {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ} (hp : Parameters m B C ξ)
    (hrec : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hlarge : log m / log (log m) ≤ (finrank ℝ E : ℝ)) :
    let H := log (log m)
    let e := finrank ℝ E
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let r := bits m (P.inputBits .full ℓ) C
    let k := P.largeMatrixCount r 1
    ∃ L u, PowerGrid.Bounds A L (exponent m) β u F ∧
      (L : ℝ) ≤ 100 * log m ∧ ((e : ℝ) + 1 + k) * L ≤ 300 * (e : ℝ) * m ∧
      (∑ i, P.matrixWeight r i) / PowerGrid.reserve (exponent m) ≤
        8 * (e : ℝ) * m / (3 * C * H) := by
  intro H e β r k
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hH : 0 < H := zero_lt_two.trans_le hp.loglog
  have hC := zero_lt_one.trans_le hp.base
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast hrec.rank_pos
  have hb : 0.03 ≤ β := by linarith only [he, hrec.cost_lower]
  have hbits := P.record_bounds ℓ hp
  have hr : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos (by norm_num) hC)
      (Nat.cast_pos.mpr (P.inputBits_pos .full ℓ))) hm) hbits.bits_lower)
  have htot := P.record_matrixWeight_le ℓ hp
  have hk : (k : ℝ) * H ≤ m := by
    have h := (P.largeMatrixCount_mul_max_le_sum_matrixWeight hr zero_le_one).trans htot
    rw [max_self, mul_one, le_div_iff₀ (by positivity)] at h
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h
    exact le_mul_of_one_le_left hH.le (by linarith only [hp.base])
  obtain ⟨L, u, hg⟩ := hrec.large hlarge
  obtain ⟨hl, hκ⟩ := length_bounds hm hp hb hrec.cost_upper hg.grid
  have hz : log m ≤ (e : ℝ) * H := (div_le_iff₀ hH).mp hlarge
  refine ⟨L, u, hg, hl, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (e : ℝ) + 1 + k)).trans ?_
    have hlog := log_le_self hm.le
    linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k),
      mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg e), hlog,
      mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg e), mul_le_mul_of_nonneg_right he hm.le]
  · have hp' := PowerGrid.reserve_pos hbits.exponent_gt_one
    have hκ' := (div_le_iff₀ (mul_pos (by norm_num) hbits.log_pos)).mp hκ
    have hκe : 1 ≤ 8 * (e : ℝ) * PowerGrid.reserve (exponent m) := by
      apply (mul_le_mul_iff_left₀ hH).mp
      linarith only [hκ', mul_le_mul_of_nonneg_left hz hp'.le]
    rw [div_le_div_iff₀ hp' (by positivity)]
    linarith only [(le_div_iff₀ (by positivity)).mp htot, mul_le_mul_of_nonneg_right hκe hm.le]

end Optimlib.DenseSDP
