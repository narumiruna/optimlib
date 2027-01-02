module

public import Optimlib.Analysis.RowCover
import Optimlib.Analysis.RowOccurrences
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.AuxiliaryRows.RowTest

open Finset Real
open scoped Classical BigOperators

variable {Ω Θ α : Type} [Fintype Ω] [Nonempty Ω] [Fintype α]
  {M L i K : ℕ} {p : ℕ → ℝ} {d : ℕ → ℕ} {h : α → ℕ} {r : RowTest Ω Θ}

def Covers (r : RowTest Ω Θ) (M L K : ℕ) (p : ℕ → ℝ) (d : ℕ → ℕ) : Prop :=
  ∀ i ∈ Icc 1 L, d i < M → ∀ (α : Type) [Fintype α] (h : α → ℕ), Fintype.card α ≤ M →
    (∀ a, h a ∈ Icc 1 i) → Nonempty (r.Cover M p i (d i) K h)

def overhead (M K : ℕ) : ℝ := (2 : ℝ) ^ M * exp (18 * M) * K

def budget (M K : ℕ) (p : ℕ → ℝ) (d : ℕ → ℕ) (i : ℕ) : ℝ :=
  overhead M K ^ i * ∏ j ∈ Icc 1 i, (p (j - 1) / p j) ^ min M (d j)

private theorem overhead_ge (M : ℕ) (hK : 1 ≤ K) : 1 ≤ overhead M K := by
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
    (one_le_exp_iff.mpr (by positivity))) (by exact_mod_cast hK)

private theorem budget_nonneg (hp : Schedule L p) (hi : i ≤ L) (d : ℕ → ℕ) (M K : ℕ) :
    0 ≤ budget M K p d i := by
  refine mul_nonneg (pow_nonneg (by unfold overhead; positivity) _) (prod_nonneg fun j hj => ?_)
  exact pow_nonneg (zero_le_one.trans (ratio_ge hp (mem_Icc.mpr
    ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hi⟩))) _

private theorem budget_step (hi : 1 ≤ i) : budget M K p d i = budget M K p d (i-1) *
    (p (i-1) / p i) ^ min M (d i) * overhead M K := by
  obtain _ | i := i
  · omega
  rw [budget, budget, prod_Icc_succ_top hi, Nat.add_sub_cancel, pow_succ]
  ring

private theorem prob_pos (hp : Schedule L p) (hi : i ≤ L) : 0 < p i := by
  by_cases he : i = 0
  · rw [he, hp.zero]; exact zero_lt_one
  exact hp.pos _ (mem_Icc.mpr ⟨Nat.pos_of_ne_zero he, hi⟩)

private theorem factors_nonneg (hp : Schedule L p) (hi : i ≤ L) (hh : ∀ a, h a ∈ Icc 1 i) :
    0 ≤ factors p i h := prod_nonneg fun a _ => mul_nonneg
  (prob_pos hp ((mem_Icc.mp (hh a)).2.trans hi)).le (zero_le_one.trans (one_le_weight _))

private theorem valid_cap {j : ℕ} (hj : j ∈ Icc 1 i) :
    min j (i - 1) ∈ Icc (min 1 (i - 1)) (i - 1) :=
  mem_Icc.mpr ⟨min_le_min_right _ (mem_Icc.mp hj).1, min_le_right _ _⟩

omit [Fintype α] in
private theorem valid_transfer (hh : ∀ a, h a ∈ Icc 1 i) (s : Finset α)
    (t : Finset ↥(occurrences M p i)) :
    ∀ a, transfer h s t a ∈ Icc (min 1 (i - 1)) (i - 1) := by
  rintro (a | a)
  · exact valid_cap (hh a.val)
  · exact valid_cap (mem_sigma.mp a.val.property).1

private def InductionBound (r : RowTest Ω Θ) (M K : ℕ) (p : ℕ → ℝ) (d : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ (α : Type) [Fintype α] (h : α → ℕ), Fintype.card α ≤ M → (∀ a, h a ∈ Icc (min 1 i) i) →
    (𝔼 x, r.value M p i h x) ≤ budget M K p d i * factors p i h

omit [Nonempty Ω] in
private theorem InductionBound.apply (ih : InductionBound r M K p d i) [DecidableEq α]
    (hα : Fintype.card α ≤ M) (hh : ∀ a, h a ∈ Icc (min 1 i) i) :
    (𝔼 x, r.value M p i h x) ≤ budget M K p d i * factors p i h := by
  have hv := ih α h hα hh
  convert hv using 3

private theorem cost_nonneg (hp : Schedule L p) (hi : i ≤ L)
    (t : Finset ↥(occurrences M p i)) : 0 ≤ ∏ a ∈ t, cost p i a.val.1 := by
  refine prod_nonneg fun a _ => div_nonneg (mul_nonneg (prob_pos hp ?_).le
    (zero_le_one.trans (one_le_weight _)))
    (div_nonneg (prob_pos hp ((Nat.sub_le _ _).trans hi)).le (prob_pos hp hi).le)
  exact (min_le_right _ _).trans ((Nat.sub_le _ _).trans hi)

omit [Nonempty Ω] in
private theorem selection_le (hp : Schedule L p) (hi : i ∈ Icc 1 L) (hh : ∀ a, h a ∈ Icc 1 i)
    (hd : d i < M) (ih : InductionBound r M K p d (i - 1))
    (s : Finset α) (t : Finset ↥(occurrences M p i)) :
    (if s.card + t.card ≤ d i then (K : ℝ) * (∏ a ∈ sᶜ, (p (h a) * weight (i - h a))) *
        𝔼 z, r.value M p (i - 1) (transfer h s t) z else 0) ≤
      (K * budget M K p d (i - 1) * (p (i - 1) / p i) ^ d i * factors p i h) *
        ∏ a ∈ t, cost p i a.val.1 := by
  have hi' := (mem_Icc.mp hi).2
  have hb := budget_nonneg hp ((Nat.sub_le i 1).trans hi') d M K
  have hz := zero_le_one.trans (ratio_ge hp hi)
  split
  · rename_i hst
    have hc : Fintype.card (↥s ⊕ ↥t) ≤ M := by
      rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
      exact hst.trans hd.le
    refine (mul_le_mul_of_nonneg_left (ih.apply hc (valid_transfer hh s t))
      (mul_nonneg (Nat.cast_nonneg K) (prod_nonneg fun a _ => mul_nonneg
        (prob_pos hp ((mem_Icc.mp (hh a)).2.trans hi')).le (zero_le_one.trans (one_le_weight _))))).trans ?_
    have he := mul_le_mul_of_nonneg_left (factor_le hp hi h hh s t hst)
      (mul_nonneg (Nat.cast_nonneg K) hb)
    convert he using 1 <;> ring
  · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg K) hb)
      (pow_nonneg hz _)) (factors_nonneg hp hi' hh)) (cost_nonneg hp hi' t)

private theorem induction_step (hM : 1 ≤ M) (hK : 1 ≤ K) (hp : Schedule L p)
    (hr : r.Valid L p) (hc : r.Covers M L K p d) (hi : i ∈ Icc 1 L)
    (ih : InductionBound r M K p d (i - 1)) : InductionBound r M K p d i := by
  intro α _ h hα hh
  obtain ⟨hlo, hi'⟩ := mem_Icc.mp hi
  rw [min_eq_left hlo] at hh
  have hb := budget_nonneg hp ((Nat.sub_le i 1).trans hi') d M K
  have hz := zero_le_one.trans (ratio_ge hp hi)
  have hf := factors_nonneg hp hi' hh
  rw [budget_step hlo]
  rcases lt_or_ge (d i) M with hd | hd
  · obtain ⟨c⟩ := hc i hi hd α h hα hh
    refine (c.expect_le hM hp hr hi hh hα hd.le).trans ?_
    refine le_trans (sum_le_sum fun s _ => sum_le_sum fun t _ => selection_le hp hi hh hd ih s t) ?_
    rw [sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, min_eq_right hd.le, ← mul_sum]
    have hs := (selection_sum_subtype hp hi M).trans (selectionBound_le hM hp hi)
    refine le_trans (mul_le_mul (pow_le_pow_right₀ one_le_two hα)
      (mul_le_mul_of_nonneg_left hs (by positivity))
      (mul_nonneg (by positivity) (sum_nonneg fun t _ => cost_nonneg hp hi' t)) (by positivity)) ?_
    unfold overhead
    exact le_of_eq (by ring)
  · rw [min_eq_left hd]
    refine (expect_le_expect fun x _ => hr.value_le_capped hi hM hp hh x).trans ?_
    refine (ih α _ hα (fun a => valid_cap (hh a))).trans ?_
    refine (mul_le_mul_of_nonneg_left (capped_le hp hi h hh hα) hb).trans ?_
    rw [mul_right_comm _ (overhead M K), mul_comm (factors p i h), ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (overhead_ge M hK)

private theorem induction_bound (hM : 1 ≤ M) (hK : 1 ≤ K) (hp : Schedule L p)
    (hr : r.Valid L p) (hc : r.Covers M L K p d) (hi : i ≤ L) : InductionBound r M K p d i := by
  induction i with
  | zero =>
    intro α _ h _ hh
    have hz (a : α) : h a = 0 := Nat.eq_zero_of_le_zero (mem_Icc.mp (hh a)).2
    have he : factors p 0 h = 1 := by simp [factors, hz, hp.zero, weight_zero]
    rw [he, budget, pow_zero, one_mul, mul_one, Icc_eq_empty_of_lt (by decide), prod_empty]
    exact expect_le univ_nonempty fun _ _ => value_le zero_le_one fun θ _ => (r.mass_bounds ..).2
  | succ j ih =>
    exact induction_step hM hK hp hr hc (mem_Icc.mpr ⟨Nat.succ_pos j, hi⟩)
      (ih (Nat.le_of_succ_le hi))

theorem expect_value_le (hM : 1 ≤ M) (hK : 1 ≤ K) (hp : Schedule L p)
    (hr : r.Valid L p) (hc : r.Covers M L K p d) (hi : i ∈ Icc 1 L)
    (hα : Fintype.card α ≤ M) (hh : ∀ a, h a ∈ Icc 1 i) :
    (𝔼 x, r.value M p i h x) ≤ budget M K p d i * factors p i h := by
  exact induction_bound hM hK hp hr hc (mem_Icc.mp hi).2 α h hα
    (by rwa [min_eq_left (mem_Icc.mp hi).1])

theorem fit_le [DecidableEq α] (hM : 1 ≤ M) (hK : 1 ≤ K) (hp : Schedule L p)
    (hr : r.Valid L p) (hc : r.Covers M L K p d) (hα : Fintype.card α = M) :
    (𝔼 x : α → Ω, if ∃ θ, (∀ j ∈ Icc 1 L, r.failure L j θ ≤ p j) ∧
      ∀ a, r.upper L L θ (x a) then (1 : ℝ) else 0) ≤
    exp (18 * M * L) * overhead M K ^ L * ∏ i ∈ Icc 1 L, (p i / p (i - 1)) ^ (M - d i) := by
  let h : α → ℕ := fun _ => L
  have he := (induction_bound hM hK hp hr hc (le_refl L)).apply (h := h) hα.le
    (fun _ => mem_Icc.mpr ⟨min_le_right _ _, le_rfl⟩)
  refine le_trans (b := exp (18 * M * L) * 𝔼 x, r.value M p L h x) ?_ ?_
  · rw [mul_expect]
    apply expect_le_expect
    intro x _
    split
    · rename_i hpass
      obtain ⟨θ, hb, hθ⟩ := hpass
      rw [← neg_neg (18 * (M : ℝ) * L), exp_neg, inv_mul_eq_div, le_div_iff₀ (exp_pos _),
        one_mul, neg_mul_eq_neg_mul, neg_mul_eq_neg_mul]
      exact (initial_weight hM hp (b := fun j => r.failure L j θ) hb).trans
        (mass_le_value (h := h) hθ)
    · exact mul_nonneg (exp_pos _).le (value_nonneg ..)
  · refine (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans_eq ?_
    unfold h factors
    rw [budget, prod_const, card_univ, hα, Nat.sub_self, weight_zero, mul_one,
      ← telescope hp M d]
    ring

end Optimlib.AuxiliaryRows.RowTest
