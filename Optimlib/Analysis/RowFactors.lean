module

public import Optimlib.Analysis.AuxiliaryRows

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset
open scoped Classical BigOperators

namespace Optimlib.AuxiliaryRows

def factors {α : Type} [Fintype α] (p : ℕ → ℝ) (i : ℕ) (h : α → ℕ) : ℝ :=
  ∏ a, p (h a) * weight (i - h a)

def transfer {α : Type} {M : ℕ} {p : ℕ → ℝ} {i : ℕ} (h : α → ℕ) (s : Finset α)
    (t : Finset ↥(occurrences M p i)) : (↥s ⊕ ↥t) → ℕ :=
  Sum.elim (fun a => min (h a.val) (i - 1)) (fun a => min a.val.val.1 (i - 1))

variable {α : Type} [Fintype α] {M L i D : ℕ} {p : ℕ → ℝ}

private theorem Schedule.pos_of_le (hp : Schedule L p) {h : ℕ} (hh : h ≤ L) : 0 < p h := by
  by_cases hz : h = 0
  · simp [hz, hp.zero]
  exact hp.pos h (mem_Icc.mpr ⟨by omega, hh⟩)

private theorem factor_nonneg (hp : Schedule L p) {h t : ℕ} (hh : h ≤ L) :
    0 ≤ p h * weight t :=
  mul_nonneg (hp.pos_of_le hh).le (zero_le_one.trans (one_le_weight _))

theorem ratio_ge (hp : Schedule L p) (hi : i ∈ Icc 1 L) : 1 ≤ p (i - 1) / p i := by
  by_cases hL : 1 < L
  · exact (one_le_pow₀ (by simp)).trans (hp.separated hL i hi)
  have hiL := (mem_Icc.mp hi).2
  rw [one_le_div (hp.pos i hi), Nat.sub_eq_zero_of_le (by omega : i ≤ 1), hp.zero]
  exact (hp.half i hi).trans (by norm_num)

private theorem cap_factor_le (hp : Schedule L p) (hi : i ∈ Icc 1 L) {h : ℕ} (hh : h ≤ i) :
    p (min h (i - 1)) * weight (i - 1 - min h (i - 1)) ≤
      p h * weight (i - h) * (p (i - 1) / p i) := by
  have hhL := hh.trans (mem_Icc.mp hi).2
  rcases hh.eq_or_lt with rfl | hlt
  · rw [min_eq_right (Nat.sub_le _ _), Nat.sub_self, Nat.sub_self, weight_zero, mul_one,
      mul_one, mul_div_cancel₀ _ (hp.pos _ hi).ne']
  rw [min_eq_left (by omega : h ≤ i - 1)]
  refine le_trans ?_ (le_mul_of_one_le_right (factor_nonneg hp hhL) (ratio_ge hp hi))
  apply mul_le_mul_of_nonneg_left _ (hp.pos_of_le hhL).le
  unfold weight
  gcongr
  omega

theorem capped_le (hp : Schedule L p) (hi : i ∈ Icc 1 L) (h : α → ℕ)
    (hh : ∀ a, h a ∈ Icc 1 i) (hd : Fintype.card α ≤ D) :
    factors p (i - 1) (fun a => min (h a) (i - 1)) ≤
      factors p i h * (p (i - 1) / p i) ^ D := by
  have hiL := (mem_Icc.mp hi).2
  calc
    _ ≤ ∏ a, p (h a) * weight (i - h a) * (p (i - 1) / p i) := by
      refine prod_le_prod₀ ?_ (fun a _ => cap_factor_le hp hi (mem_Icc.mp (hh a)).2)
      exact fun a _ => factor_nonneg hp ((min_le_left _ _).trans ((mem_Icc.mp (hh a)).2.trans hiL))
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (ratio_ge hp hi) hd) ?_
      exact prod_nonneg fun a _ => factor_nonneg hp ((mem_Icc.mp (hh a)).2.trans hiL)

theorem factor_le (hp : Schedule L p) (hi : i ∈ Icc 1 L) (h : α → ℕ)
    (hh : ∀ a, h a ∈ Icc 1 i) (s : Finset α) (t : Finset ↥(occurrences M p i))
    (hd : s.card + t.card ≤ D) :
    (∏ a ∈ sᶜ, p (h a) * weight (i - h a)) * factors p (i - 1) (transfer h s t) ≤
      factors p i h * (p (i - 1) / p i) ^ D * ∏ a ∈ t, cost p i a.val.1 := by
  have hiL := (mem_Icc.mp hi).2
  have hs := capped_le (D := D - t.card) hp hi (fun a : ↥s => h a.val) (fun a => hh a.val)
    (by rw [Fintype.card_coe]; exact Nat.le_sub_of_add_le hd)
  have hcompl : 0 ≤ ∏ a ∈ sᶜ, p (h a) * weight (i - h a) :=
    prod_nonneg fun a _ => factor_nonneg hp ((mem_Icc.mp (hh a)).2.trans hiL)
  have hs' := mul_le_mul_of_nonneg_left hs hcompl
  rw [factors, factors, prod_coe_sort s (fun a => p (h a) * weight (i - h a)),
    ← mul_assoc, prod_compl_mul_prod] at hs'
  have ht : (∏ a : ↥t, p (min a.val.val.1 (i - 1)) * weight (i - 1 - min a.val.val.1 (i - 1))) =
      (p (i - 1) / p i) ^ t.card * ∏ a ∈ t, cost p i a.val.1 := by
    rw [← prod_coe_sort t (fun a => cost p i a.val.1), ← Fintype.card_coe t, ← card_univ,
      ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun a _ => ?_
    rw [cost, mul_div_cancel₀ _ (zero_lt_one.trans_le (ratio_ge hp hi)).ne',
      show i - 1 - min a.val.val.1 (i - 1) = i - 1 - a.val.val.1 by omega]
  rw [factors, Fintype.prod_sum_type, ← mul_assoc]
  simp only [transfer, Sum.elim_inl, Sum.elim_inr]
  refine (mul_le_mul_of_nonneg_right hs' ?_).trans_eq ?_
  · exact prod_nonneg fun a _ => factor_nonneg hp ((min_le_right _ _).trans
      ((Nat.sub_le i 1).trans hiL))
  · rw [ht, ← mul_assoc, mul_assoc _ (_ ^ _) (_ ^ _), ← pow_add, Nat.sub_add_cancel (by omega),
      factors]

theorem telescope (hp : Schedule L p) (M : ℕ) (d : ℕ → ℕ) :
    p L ^ M * (∏ i ∈ Icc 1 L, (p (i - 1) / p i) ^ min M (d i)) =
      ∏ i ∈ Icc 1 L, (p i / p (i - 1)) ^ (M - d i) := by
  have hprod (k : ℕ) (hk : k ≤ L) : (∏ i ∈ Icc 1 k, p i / p (i - 1)) = p k := by
    induction k with
    | zero => simp [hp.zero]
    | succ k ih =>
      have hk' : k ≤ L := by omega
      rw [prod_Icc_succ_top (Nat.succ_pos k), ih hk', Nat.add_sub_cancel,
        mul_div_cancel₀ _ (hp.pos_of_le hk').ne']
  rw [← hprod L le_rfl, ← prod_pow, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  have hprev := (Nat.sub_le i 1).trans (mem_Icc.mp hi).2
  have hdiv := div_ne_zero (hp.pos i hi).ne' (hp.pos_of_le hprev).ne'
  rw [← inv_div (p i) (p (i - 1)), inv_pow, ← pow_sub₀ _ hdiv (min_le_left _ _),
    show M - min M (d i) = M - d i by omega]

end Optimlib.AuxiliaryRows
