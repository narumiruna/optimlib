module

public import Optimlib.Analysis.PowerChargeBound
public import Optimlib.Cone.PositiveSemidefinite.RecordCharge

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.DenseSDP

open Module Real RecordPrecision Finset

variable {n m ℓ A : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)

open RecordGrid PairedSavings in
theorem record_small_loss {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ} (hp : Parameters m B C ξ)
    (hrec : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hsmall : (finrank ℝ E : ℝ) < log m / log (log m)) {b : ℝ} (hb : 0 ≤ b)
    (hb' : b ≤ PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E)
    {f : ℝ → ℝ} (hf : Monotone f) (h0 : f 0 = 0) (hle : ∀ t, f t ≤ t) :
    let e := finrank ℝ E
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let δ := width e (log (log m)) β
    let L := stages δ
    let r := bits m (P.inputBits .full ℓ) C * step A δ
    let φ := f ∘ forward β (fraction δ)
    let ψ := f ∘ reverseExponent δ β
    let q := fun i => if i = L then b else f (alphabet L β b (fraction δ) i)
    (∑ i ∈ range L, (P.largeMatrixCount r ((RecordGrid.precision A δ : ℝ) - scale A δ (i+1)) : ℝ) *
      (φ (i+1) - φ i)) +
    (∑ i ∈ range L, (P.largeMatrixCount r 0 : ℝ) *
      (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤ 90000000 * (e : ℝ) * m / (C * B) := by
  intro e β δ L r φ ψ q
  let k := (P.largeMatrixCount r 0 : ℝ)
  have hk : 0 ≤ k := Nat.cast_nonneg _
  have hg := hrec.small hsmall
  have hL : 0 < L := hg.stages_pos
  have hm : ∀ i < L, φ i ≤ φ (i+1) := by
    intro i hi
    apply hf
    rw [forward, forward, ite_eq_right (Nat.succ_ne_zero i)]
    split
    · exact add_nonneg (mul_nonneg (hb.trans hb') (by unfold fraction; positivity)) (by norm_num)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Nat.le_succ _)) (Nat.cast_nonneg _)) (hb.trans hb')) _
  have ht (i) (hi : i < L) :
      (P.largeMatrixCount r ((RecordGrid.precision A δ : ℝ) - scale A δ (i+1)) : ℝ) ≤ k := by
    have hl : scale A δ (i+1) ≤ RecordGrid.precision A δ :=
      (hg.strictMono.monotone hi).trans ((Nat.le_add_right _ 748).trans hg.last)
    unfold k largeMatrixCount
    refine Nat.cast_le.mpr (card_le_card fun j hj => ?_)
    exact mem_filter.mpr ⟨mem_univ j, lt_of_le_of_lt (sub_nonneg.mpr (Nat.cast_le.mpr hl))
      (mem_filter.mp hj).2⟩
  refine le_trans (add_le_add (sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (ht i (mem_range.mp hi)) (sub_nonneg.mpr (hm i (mem_range.mp hi))))
    le_rfl) ?_
  rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_range_sub, sum_range_sub,
    sum_range_sub' (fun i => ψ (i + 1)), zero_add, ← mul_add]
  have hφ₀ : φ 0 = 0 := by simp [φ, forward, h0]
  have hφ : φ L ≤ β + 0.04 := by
    refine (hle _).trans_eq ?_
    rw [forward, ite_eq_right hL.ne', fraction, div_self (by positivity), mul_one]
  have hψ₀ : ψ (L+1) = 0 := by simp [ψ, reverseExponent, L, h0]
  have hψ : ψ 1 ≤ β + 0.04 := by
    refine (hle _).trans_eq ?_
    rw [reverseExponent, ite_eq_right (not_lt.mpr hL)]
    simp [fraction]
  have hq₀ : q 0 = 0 := by simp [q, hL.ne, alphabet, h0]
  have hq : q L = b := ite_eq_left rfl
  have hsum : φ L - φ 0 + (ψ 1 - ψ (L+1) + (q L - q 0)) ≤ 3 * (β + 1) := by
    linarith only [hφ₀, hφ, hψ₀, hψ, hq₀, hq, hb']
  refine (mul_le_mul_of_nonneg_left hsum hk).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left (P.record_small_charge hp hrec hsmall).2.1
    (by norm_num : (0 : ℝ) ≤ 3)).trans_eq ?_
  ring

open PowerGrid in
theorem record_large_loss {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ} (hp : Parameters m B C ξ)
    (hrec : ProfileRecord.Scheduled ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
      B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hlarge : log m / log (log m) ≤ (finrank ℝ E : ℝ)) :
    let H := log (log m)
    let e := finrank ℝ E
    let β := PenalizedMinimizer.cost ((2 : ℝ) ^ ℓ) E
    let p := exponent m
    let r := bits m (P.inputBits .full ℓ) C
    ∃ L u, PowerGrid.Bounds A L p β u F ∧
      (L : ℝ) ≤ 100 * log m ∧ ((e : ℝ) + 1 + P.largeMatrixCount r 1) * L ≤ 300 * (e : ℝ) * m ∧
      ∀ φ ψ q, Charges L p β u φ ψ q →
        (∑ i ∈ range L, (P.largeMatrixCount r ((A : ℝ) - 1 - scale A L u (i+1)) : ℝ) *
          (φ (i+1) - φ i)) +
        (∑ i ∈ range L, (P.largeMatrixCount r (padding A p u (i+1)) : ℝ) *
          (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤ 112 * (e : ℝ) * m / (3 * C * H) := by
  intro H e β p r
  obtain ⟨L, u, hg, hl, hk, hcost⟩ := P.record_large_charge hp hrec hlarge
  refine ⟨L, u, hg, hl, hk, ?_⟩
  intro φ ψ q hc
  have he : 1 ≤ (e : ℝ) := by exact_mod_cast hrec.rank_pos
  have hb : 0.03 ≤ β := by linarith only [he, hrec.cost_lower]
  have hβ : 0 ≤ β := by linarith only [hb]
  have hbits := P.record_bounds ℓ hp
  have hP : β ^ p ≤ (A : ℝ) - 1 := charge_scale hbits.exponent_gt_one hb hp.budget
    hbits.exponent_le_two hrec.time_lower
  have hr : 0 < r := Nat.cast_pos.mp (lt_of_lt_of_le
    (div_pos (mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hp.base))
      (Nat.cast_pos.mpr (P.inputBits_pos .full ℓ))) (Nat.cast_pos.mpr (NeZero.pos m))) hbits.bits_lower)
  refine (hc.total_le (S := univ) (w := P.matrixWeight r)
    (a := fun i => (A : ℝ) - 1 - scale A L u i) (g := padding A p u)
    hg.grid hbits.exponent_gt_one hβ hP
    (fun i hi => gap_le_remaining hg.grid ((Real.rpow_nonneg hβ _).trans hP) (i+1) hi)
    (fun _ _ => le_rfl) (fun j _ => (P.matrixWeight_eq_zero_or_one_lt hr j).imp_right le_of_lt)).trans ?_
  refine (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 14)).trans_eq ?_
  ring

end Optimlib.DenseSDP
