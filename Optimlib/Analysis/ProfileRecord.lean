module

public import Optimlib.Analysis.ApproximationProfile
public import Optimlib.Analysis.RecordSelection
import Optimlib.Analysis.PenalizedGram
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.ProfileRecord

open Module Real Finset RationalSubspace PenalizedMinimizer ApproximationProfile RecordSelection

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

def jointF (W R : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (s : ℕ) : ℝ :=
  min (F W R x s) (F W R y s)

def jointG (W R : ℝ) (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) (s : ℕ) : ℝ :=
  min (G W R x s) (G W R y s)

structure IsRecord (W R B H z p K : ℝ) (T A : ℕ) (F G : ℕ → ℝ)
    (v : EuclideanSpace ℝ ι) (E : Submodule ℝ (ι → ℝ)) : Prop where
  selected : ∃ β rank side, IsSelected T B H z p K (logb W (√2)) G F β rank side A ∧
    rank A = finrank ℝ E ∧ β A = cost W E
  mem : A ∈ Ioc 0 T
  charged : A ∈ chargedTimes (score G p) B T
  strict : runningMax (score G p) (A - 1) < runningMax (score G p) A
  record : runningMax (score G p) A = A / (G A) ^ p
  lower : B ≤ runningMax (score G p) A
  upper : runningMax (score G p) A ≤ 3 * B
  choice : IsChoice W R v A E
  wins : G A = value W R v A E
  distance_le : distance v E ≤ W ^ (2 * K) * (R ^ A)⁻¹
  approx : distance v E ≤ (R ^ (A - 1))⁻¹
  rank_pos : 0 < finrank ℝ E
  cost_lower : 0.03 * (finrank ℝ E : ℝ) ≤ cost W E
  cost_upper : cost W E ≤ 2 * K
  time_lower : B * (cost W E) ^ p ≤ A
  profile : ∀ s ∈ Ioc 0 A, cost W E * ((s : ℝ) / A) ^ p⁻¹ - logb W (√2) ≤ F s
  clipped : (finrank ℝ E : ℝ) < z / H → ∀ s ∈ Ioc 0 A,
    cost W E * min 1 ((s : ℝ) / ((1 - 1 / (30 * (finrank ℝ E : ℝ) * H)) * A)) -
      logb W (√2) ≤ F s

variable {W R B H z p K : ℝ} {T A s : ℕ}
  {x v : EuclideanSpace ℝ ι} {y : EuclideanSpace ℝ κ} {E : Submodule ℝ (ι → ℝ)}

theorem jointF_monotone (hW : 1 < W) (hR : 1 ≤ R) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : Monotone (jointF W R x y) :=
  (F_monotone hW hR x).min (F_monotone hW hR y)

theorem jointG_monotone (hW : 1 < W) (hR : 1 ≤ R) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) : Monotone (jointG W R x y) :=
  (G_monotone hW hR x).min (G_monotone hW hR y)

theorem jointG_le_jointF_add (hW : 1 < W) (hR : 0 < R) (x : EuclideanSpace ℝ ι)
    (y : EuclideanSpace ℝ κ) (s : ℕ) : jointG W R x y s ≤ jointF W R x y s + logb W (√2) := by
  rw [jointF, ← min_add_add_right]
  exact min_le_min (G_le_F_add hW hR x s) (G_le_F_add hW hR y s)

private theorem single_bounds (hW : 1 < W) (hR : 1 ≤ R) (hs : 0 < s)
    (hzero : 2 * K < logb W (1 + R ^ 2 * ‖v‖ ^ 2) / 2) (hG : G W R v s ≤ 2 * K) :
    0.03 ≤ G W R v s ∧ ∀ E ∈ minimizers (value W R v s) {U | IsRational U},
      E ≠ ⊥ ∧ distance v E ≤ W ^ (2 * K) * (R ^ s)⁻¹ := by
  apply G_bounds hW (zero_lt_one.trans_le hR) hG
  apply hzero.trans_le
  exact div_le_div_of_nonneg_right (logb_le_logb_of_le hW (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hR (Nat.le_mul_of_pos_right 2 hs)) (sq_nonneg _)) _)) zero_le_two

theorem bounds (hW : 1 < W) (hR : 1 ≤ R) (hν : logb W (√2) ≤ K)
    (hzeroX : 2 * K < logb W (1 + R ^ 2 * ‖x‖ ^ 2) / 2)
    (hzeroY : 2 * K < logb W (1 + R ^ 2 * ‖y‖ ^ 2) / 2)
    (hF : jointF W R x y T < K) (hs : s ∈ Ioc 0 T) :
    0.03 ≤ jointG W R x y s ∧ jointG W R x y s ≤ jointF W R x y s + logb W (√2) ∧
      jointF W R x y s + logb W (√2) ≤ K + logb W (√2) ∧ K + logb W (√2) ≤ 2 * K := by
  obtain ⟨hs₀, hsT⟩ := mem_Ioc.mp hs
  have hcomp := jointG_le_jointF_add hW (zero_lt_one.trans_le hR) x y s
  have hterm := add_le_add_left ((jointF_monotone hW hR x y hsT).trans hF.le) (logb W (√2))
  have hupper := (add_le_add_right hν K).trans_eq (two_mul K).symm
  refine ⟨?_, hcomp, hterm, hupper⟩
  have hG := hcomp.trans (hterm.trans hupper)
  unfold jointG at hG ⊢
  rcases min_choice (G W R x s) (G W R y s) with h | h
  · rw [h] at hG ⊢
    exact (single_bounds hW hR hs₀ hzeroX hG).1
  · rw [h] at hG ⊢
    exact (single_bounds hW hR hs₀ hzeroY hG).1

private theorem winner_cost {g : ℝ} (hW : 1 < W) (hR : 1 ≤ R) (hs : 0 < s)
    (hzero : 2 * K < logb W (1 + R ^ 2 * ‖v‖ ^ 2) / 2) (hg : g ≤ 2 * K)
    (hE : IsChoice W R v s E) (hwin : g = G W R v s) :
    0 < finrank ℝ E ∧ 0.03 * (finrank ℝ E : ℝ) ≤ cost W E ∧ cost W E ≤ g := by
  subst g
  have hne := ((single_bounds hW hR hs hzero hg).2 E hE.1).1
  exact ⟨Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hne),
    le_add_of_nonneg_left (logb_nonneg hW (one_le_height E)),
    (cost_le_value hW R v s E).trans_eq (G_eq_of_mem_minimizers hE.1).symm⟩

private theorem isRecord_of_selected {F G β : ℕ → ℝ} {rank : ℕ → ℕ} {side : ℕ → Bool}
    (hW : 1 < W) (hR : 0 < R) (hscale : W ^ (2 * K) ≤ R) (hG : G A ≤ 2 * K)
    (hA : IsSelected T B H z p K (logb W (√2)) G F β rank side A)
    (hE : IsChoice W R v A E) (hwin : G A = value W R v A E)
    (he : rank A = finrank ℝ E) (hβ : β A = cost W E) :
    IsRecord W R B H z p K T A F G v E := by
  have hd := distance_le_of_value_le hW hR (hwin.ge.trans hG)
  have ht : W ^ (2 * K) * (R ^ A)⁻¹ ≤ (R ^ (A - 1))⁻¹ := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (mem_Ioc.mp hA.mem).1.ne'
    rw [Nat.succ_sub_one, pow_succ, mul_inv_rev]
    exact (mul_le_mul_of_nonneg_right hscale (by positivity)).trans_eq (mul_inv_cancel_left₀ hR.ne' _)
  refine ⟨⟨β, rank, side, hA, he, hβ⟩, hA.mem, hA.charged, hA.strict, hA.record, hA.lower,
    hA.upper, hE, hwin, hd, hd.trans ht, he ▸ hA.rank_pos, ?_, hβ ▸ hA.cost_upper,
    hβ ▸ hA.time_lower, hβ ▸ hA.profile, ?_⟩
  · simpa only [he, hβ] using hA.cost_lower
  · simpa only [he, hβ] using hA.clipped

theorem exists_record (hW : 1 < W) (hR : 1 ≤ R) (hscale : W ^ (2 * K) ≤ R)
    (hK : 0 < K) (hν : logb W (√2) ≤ K)
    (hzeroX : 2 * K < logb W (1 + R ^ 2 * ‖x‖ ^ 2) / 2)
    (hzeroY : 2 * K < logb W (1 + R ^ 2 * ‖y‖ ^ 2) / 2)
    (hF : jointF W R x y T < K) (hB : 1 / (0.03 : ℝ) ^ 2 ≤ B) (hH : 2 ≤ H)
    (hz : 0 < z) (hlog : log z ≤ H) (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hT : 2 * B * (2 * K) ^ p ≤ (T : ℝ)) :
    ∃ A, (∃ E, IsRecord W R B H z p K T A (jointF W R x y) (jointG W R x y) x E) ∨
      (∃ E, IsRecord W R B H z p K T A (jointF W R x y) (jointG W R x y) y E) := by
  have hG (s) (hs : s ∈ Ioc 0 T) : 0.03 ≤ jointG W R x y s ∧ jointG W R x y s ≤ 2 * K ∧
      jointG W R x y s ≤ jointF W R x y s + logb W (√2) := by
    obtain ⟨hl, hc, hf, hu⟩ := bounds hW hR hν hzeroX hzeroY hF hs
    exact ⟨hl, hc.trans (hf.trans hu), hc⟩
  choose X hX hx using G_attained hW R x
  choose Y hY hy using G_attained hW R y
  let side (s : ℕ) := decide (G W R x s ≤ G W R y s)
  let rank (s : ℕ) := bif side s then finrank ℝ (X s) else finrank ℝ (Y s)
  let β (s : ℕ) := bif side s then cost W (X s) else cost W (Y s)
  have winX (s) (hs : side s = true) : jointG W R x y s = G W R x s :=
    min_eq_left (of_decide_eq_true hs)
  have winY (s) (hs : side s = false) : jointG W R x y s = G W R y s :=
    min_eq_right (not_le.mp (of_decide_eq_false hs)).le
  have hβ (s) (hs : s ∈ Ioc 0 T) : 0 < rank s ∧ 0.03 * (rank s : ℝ) ≤ β s ∧
      β s ≤ jointG W R x y s := by
    cases h : side s with
    | false =>
      simpa only [rank, β, h, Bool.cond_false] using winner_cost hW hR (mem_Ioc.mp hs).1 hzeroY
        (hG s hs).2.1 (hY s) (winY s h)
    | true =>
      simpa only [rank, β, h, Bool.cond_true] using winner_cost hW hR (mem_Ioc.mp hs).1 hzeroX
        (hG s hs).2.1 (hX s) (winX s h)
  have hsame (i j) (he : rank i = rank j) (hside : side i = side j) : β i = β j := by
    cases h : side j with
    | false =>
      simp only [rank, β, hside, h, Bool.cond_false] at he ⊢
      exact (hY i).cost_eq_of_finrank_eq (hY j) hW hR (isSubmodular hW R y _) he
    | true =>
      simp only [rank, β, hside, h, Bool.cond_true] at he ⊢
      exact (hX i).cost_eq_of_finrank_eq (hX j) hW hR (isSubmodular hW R x _) he
  obtain ⟨A, hA⟩ := exists_selected hB hH hz hlog hp hp' hK hT
    ((jointG_monotone hW hR x y).monotoneOn _) hG (fun i hi => hβ i (mem_filter.mp hi).1)
    (fun i _ j _ => hsame i j)
  have hupper := (hG A hA.mem).2.1
  refine ⟨A, ?_⟩
  cases h : side A with
  | false =>
    refine Or.inr ⟨Y A, isRecord_of_selected hW (zero_lt_one.trans_le hR) hscale hupper hA
      (hY A) ((winY A h).trans (hy A)) ?_ ?_⟩ <;> simp [rank, β, h]
  | true =>
    refine Or.inl ⟨X A, isRecord_of_selected hW (zero_lt_one.trans_le hR) hscale hupper hA
      (hX A) ((winX A h).trans (hx A)) ?_ ?_⟩ <;> simp [rank, β, h]

end Optimlib.ProfileRecord
