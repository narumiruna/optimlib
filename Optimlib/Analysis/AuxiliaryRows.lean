module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Real

namespace Optimlib.AuxiliaryRows

structure Schedule (L : ℕ) (p : ℕ → ℝ) : Prop where
  zero : p 0 = 1
  pos : ∀ h ∈ Icc 1 L, 0 < p h
  half : ∀ h ∈ Icc 1 L, p h ≤ 1 / 2
  separated : 1 < L → ∀ h ∈ Icc 1 L, ((L : ℝ) + 1) ^ 4 ≤ p (h - 1) / p h

def weight (t : ℕ) : ℝ := ((t : ℝ) + 1) ^ 2

def count (M : ℕ) (p : ℕ → ℝ) (i h : ℕ) : ℕ :=
  if h ≤ i then ⌈4 * (M : ℝ) / p h * (2 - 1 / (↑(i - h : ℕ) + 1))⌉₊ else 0

def occurrences (M : ℕ) (p : ℕ → ℝ) (i : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 i).sigma fun h => range (count M p i h)

def cost (p : ℕ → ℝ) (i h : ℕ) : ℝ :=
  p (min h (i - 1)) * weight (i - 1 - h) / (p (i - 1) / p i)

def selectionBound (M L : ℕ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  (1 + p i) ^ count M p i i *
    ∏ h ∈ Icc 1 (i - 1), (1 + p h / ((L : ℝ) + 1) ^ 2) ^ count M p i h

variable {M L i h g j : ℕ} {p : ℕ → ℝ}

private theorem mem_stages (hi : i ≤ L) (hh : h ∈ Icc 1 i) : h ∈ Icc 1 L :=
  mem_Icc.mpr ⟨(mem_Icc.mp hh).1, (mem_Icc.mp hh).2.trans hi⟩

private theorem Schedule.prob (hp : Schedule L p) (hh : h ≤ L) : 0 < p h ∧ p h ≤ 1 := by
  by_cases hz : h = 0
  · simp [hz, hp.zero]
  have hk : h ∈ Icc 1 L := mem_Icc.mpr ⟨by omega, hh⟩
  exact ⟨hp.pos h hk, (hp.half h hk).trans (by norm_num)⟩

theorem weight_zero : weight 0 = 1 := by simp [weight]

theorem one_le_weight (t : ℕ) : 1 ≤ weight t :=
  one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem weight_le {t : ℕ} (ht : t ≤ L) : weight t ≤ ((L : ℝ) + 1) ^ 2 := by
  unfold weight
  gcongr

private theorem weight_mul_le (hp : Schedule L p) (hi : i ≤ L) (hh : h ∈ Icc 1 i)
    (hlt : h < i) : weight (i - h) * p h ≤ 1 := by
  have hL := mem_stages hi hh
  have h1 := (mem_Icc.mp hh).1
  have hsep := hp.separated (by omega) h hL
  have hw : weight (i - h) ≤ ((L : ℝ) + 1) ^ 4 :=
    (weight_le (by omega : i - h ≤ L)).trans
      (pow_le_pow_right₀ (by simp) (by decide))
  exact ((le_div_iff₀ (hp.pos h hL)).mp (hw.trans hsep)).trans (hp.prob (by omega)).2

theorem count_mul_le (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ≤ L)
    (hh : h ∈ Icc 1 i) : (count M p i h : ℝ) * p h ≤ 9 * M := by
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  obtain ⟨hpos, hle⟩ := hp.prob ((mem_Icc.mp hh).2.trans hi)
  let t : ℝ := ↑(i - h : ℕ)
  have ht : 0 ≤ t := by unfold t; positivity
  have h1 : 1 / (t + 1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hu := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ 4 * (M : ℝ) / p h by positivity)
    (show 0 ≤ 2 - 1 / (t + 1) by linarith))
  have hu' := mul_lt_mul_of_pos_right hu hpos
  rw [add_mul, mul_right_comm _ (2 - _) (p h), div_mul_cancel₀ _ hpos.ne'] at hu'
  rw [count, ite_eq_left (mem_Icc.mp hh).2]
  linarith only [hu', hle, hM', show 0 ≤ (M : ℝ) * (1 / (t + 1)) by positivity]

private theorem increment_pos {m t q r : ℝ} (hm : 1 ≤ m) (ht : 1 ≤ t) (hq : 0 < q)
    (hsep : (t + 1) ^ 2 * q ≤ 1) (hr : r ≤ m) :
    m / ((t + 1) ^ 2 * q) ≤ (⌈4 * m / q * (2 - 1 / (t + 1))⌉₊ : ℝ) -
      ⌈4 * m / q * (2 - 1 / t)⌉₊ - r := by
  have hm' : 0 < m := by linarith
  have ht' : 0 < t := by linarith
  have h1 : m ≤ m / ((t + 1) ^ 2 * q) :=
    (le_div_iff₀ (by positivity)).mpr (mul_le_of_le_one_right hm'.le hsep)
  have h2 : 4 * (m / ((t + 1) ^ 2 * q)) ≤
      4 * m / q * (2 - 1 / (t + 1)) - 4 * m / q * (2 - 1 / t) := by
    field_simp
    linarith
  have h3 : 1 / t ≤ 1 := (div_le_iff₀ ht').mpr (by linarith)
  have hu := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ 4 * m / q by positivity)
    (show 0 ≤ 2 - 1 / t by linarith))
  have hl := Nat.le_ceil (4 * m / q * (2 - 1 / (t + 1)))
  linarith only [hm, h1, hr, h2, hu, hl]

theorem increment (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ≤ L) (hh : h ∈ Icc 1 i)
    (hg : g ≤ M) : (M : ℝ) / (weight (i - h) * p h) ≤
      (count M p i h : ℝ) - count M p (i - 1) h - g := by
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hg' : (g : ℝ) ≤ M := by exact_mod_cast hg
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hh
  obtain ⟨hpos, hle⟩ := hp.prob (hhi.trans hi)
  rw [count, ite_eq_left hhi, count]
  rcases hhi.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (by omega), Nat.sub_self, weight_zero, Nat.cast_zero, zero_add, div_one,
      one_mul, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    have h1 : (M : ℝ) ≤ M / p h :=
      (le_div_iff₀ hpos).mpr (mul_le_of_le_one_right (by positivity) hle)
    rw [mul_div_assoc]
    linarith only [hg', Nat.le_ceil (4 * ((M : ℝ) / p h)), h1, hM']
  · have ht : 1 ≤ (↑(i - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ i - h)
    rw [ite_eq_left (by omega), show (↑(i - 1 - h : ℕ) : ℝ) + 1 = ↑(i - h : ℕ) by
      exact_mod_cast (by omega : i - 1 - h + 1 = i - h)]
    exact increment_pos hM' ht hpos (weight_mul_le hp hi hh hlt) hg'

private theorem pass_le {q b w : ℝ} {N F : ℕ} (hq : 0 < q) (hw : 1 ≤ w)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hN : (j : ℝ) / (w * q) ≤ (N : ℝ) - F - g) :
    (b + q) ^ j * (1 - b) ^ (N - g) ≤ (w * q) ^ j * (1 - b) ^ F := by
  have hw' : 0 < w := by linarith
  have hq' : 0 < w * q := by positivity
  have hagg : (F : ℝ) + g ≤ N := by linarith [show 0 ≤ (j : ℝ) / (w * q) by positivity]
  have hle : F + g ≤ N := by exact_mod_cast hagg
  have hF : F ≤ N - g := by omega
  have hbudget : (j : ℝ) / (w * q) ≤ ((N - g - F : ℕ) : ℝ) := by
    rw [Nat.cast_sub hF, Nat.cast_sub (by omega : g ≤ N)]
    linarith
  have h1 : b + q ≤ w * q * exp (b / (w * q)) := by
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (b / (w * q))) hq'.le
    rw [mul_add, mul_div_cancel₀ _ hq'.ne', mul_one] at h2
    linarith [mul_le_mul_of_nonneg_right hw hq.le]
  have h3 : 1 - b ≤ exp (-b) := by linarith [add_one_le_exp (-b)]
  have h4 : 0 ≤ 1 - b := sub_nonneg.mpr hb'
  have h5 : (b + q) ^ j * (1 - b) ^ (N - g - F) ≤ (w * q) ^ j := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 j)
      (pow_le_pow_left₀ h4 h3 (N - g - F)) (pow_nonneg h4 _) (by positivity)).trans ?_
    rw [mul_pow, mul_assoc, ← exp_natCast_mul, ← exp_natCast_mul, ← exp_add]
    refine mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr ?_)
    rw [show (j : ℝ) * (b / (w * q)) = (j : ℝ) / (w * q) * b by ring]
    linarith only [mul_le_mul_of_nonneg_right hbudget hb]
  have h6 := mul_le_mul_of_nonneg_right h5 (pow_nonneg h4 F)
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hF] at h6
  exact h6

theorem weighted_step (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ≤ L) (hh : h ∈ Icc 1 i)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (hj : j ≤ M) (hg : g ≤ M) :
    (b + p h) ^ j * (1 - b) ^ (count M p i h - g) ≤
      (weight (i - h) * p h) ^ j * (1 - b) ^ count M p (i - 1) h := by
  have hpos := hp.pos h (mem_stages hi hh)
  refine pass_le hpos (one_le_weight _) hb hb' (le_trans ?_ (increment hM hp hi hh hg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hj)
    (mul_nonneg (zero_le_one.trans (one_le_weight _)) hpos.le)

theorem weighted_product (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ≤ L)
    {b : ℕ → ℝ} {j g : ℕ → ℕ} (hb : ∀ h ∈ Icc 1 i, 0 ≤ b h ∧ b h ≤ 1)
    (hj : ∀ h ∈ Icc 1 i, j h ≤ M) (hg : ∀ h ∈ Icc 1 i, g h ≤ M) :
    (∏ h ∈ Icc 1 i, (b h + p h) ^ j h * (1 - b h) ^ (count M p i h - g h)) ≤
      (∏ h ∈ Icc 1 i, (weight (i - h) * p h) ^ j h) *
        ∏ h ∈ Icc 1 i, (1 - b h) ^ count M p (i - 1) h := by
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ ?_ (fun h hh => weighted_step hM hp hi hh (hb h hh).1 (hb h hh).2
    (hj h hh) (hg h hh))
  intro h hh
  exact mul_nonneg (pow_nonneg (add_nonneg (hb h hh).1 (hp.pos h (mem_stages hi hh)).le) _)
    (pow_nonneg (sub_nonneg.mpr (hb h hh).2) _)

theorem cost_self (hp : Schedule L p) (hi : i ≤ L) : cost p i i = p i := by
  have hpos := (hp.prob ((Nat.sub_le i 1).trans hi)).1
  rw [cost, min_eq_right (Nat.sub_le i 1), Nat.sub_eq_zero_of_le (Nat.sub_le i 1),
    weight_zero, mul_one, div_div_eq_mul_div, mul_comm, mul_div_cancel_right₀ _ hpos.ne']

theorem cost_le (hp : Schedule L p) (hi : i ≤ L) (hh : h ∈ Icc 1 (i - 1)) :
    0 ≤ cost p i h ∧ cost p i h ≤ p h / ((L : ℝ) + 1) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp hh
  have hpos := (hp.prob (by omega : h ≤ L)).1
  have hz := hp.separated (by omega) i (mem_Icc.mpr ⟨by omega, hi⟩)
  have hz' : 0 < p (i - 1) / p i := lt_of_lt_of_le (by positivity) hz
  rw [cost, min_eq_left hhi]
  constructor
  · exact div_nonneg (mul_nonneg hpos.le (zero_le_one.trans (one_le_weight _))) hz'.le
  rw [div_le_div_iff₀ hz' (by positivity), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hpos.le
  refine (mul_le_mul_of_nonneg_right (weight_le (by omega : i - 1 - h ≤ L))
    (sq_nonneg _)).trans ?_
  linarith only [hz]

theorem selection_sum_le (hp : Schedule L p) (hi : i ∈ Icc 1 L) (M : ℕ) :
    (∑ s ∈ (occurrences M p i).powerset, ∏ x ∈ s, cost p i x.1) ≤
      selectionBound M L p i := by
  obtain ⟨hi₀, hiL⟩ := mem_Icc.mp hi
  obtain _ | k := i
  · omega
  rw [← prod_one_add, occurrences, prod_sigma]
  simp only [prod_const, card_range, prod_Icc_succ_top (Nat.succ_pos k), cost_self hp hiL,
    selectionBound, Nat.add_sub_cancel]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ ?_ ?_) (by have := hp.pos _ hi; positivity)
  · intro h hh
    exact pow_nonneg (add_nonneg zero_le_one (cost_le hp hiL hh).1) _
  · intro h hh
    obtain ⟨h₀, h₁⟩ := cost_le hp hiL hh
    exact pow_le_pow_left₀ (add_nonneg zero_le_one h₀) (add_le_add_right h₁ _) _

private theorem one_add_pow_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    (1 + x) ^ n ≤ exp (n * x) := by
  rw [exp_natCast_mul, add_comm]
  exact pow_le_pow_left₀ (by positivity) (add_one_le_exp x) _

theorem selectionBound_le (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ∈ Icc 1 L) :
    selectionBound M L p i ≤ exp (18 * M) := by
  obtain ⟨hi₀, hiL⟩ := mem_Icc.mp hi
  have hself : (1 + p i) ^ count M p i i ≤ exp (9 * M) :=
    (one_add_pow_le (hp.pos i hi).le _).trans (exp_monotone
      (count_mul_le hM hp hiL (mem_Icc.mpr ⟨hi₀, le_rfl⟩)))
  have hrest : (∏ h ∈ Icc 1 (i - 1), (1 + p h / ((L : ℝ) + 1) ^ 2) ^ count M p i h) ≤
      exp (9 * M) := by
    calc
      _ ≤ ∏ _h ∈ Icc 1 (i - 1), exp (9 * M / ((L : ℝ) + 1) ^ 2) := by
        refine prod_le_prod₀ ?_ ?_
        · intro h hh
          have := hp.pos h (mem_stages (by omega : i - 1 ≤ L) hh)
          positivity
        · intro h hh
          have := hp.pos h (mem_stages (by omega : i - 1 ≤ L) hh)
          refine (one_add_pow_le (by positivity) _).trans (exp_monotone ?_)
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (count_mul_le hM hp hiL (mem_stages (Nat.sub_le i 1) hh)) (sq_nonneg _)
      _ ≤ _ := by
        rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← exp_natCast_mul, exp_le_exp,
          ← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
        have hle : (↑(i - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast (by omega : i - 1 ≤ L)
        exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (L : ℝ)]) (by positivity)
  unfold selectionBound
  refine (mul_le_mul hself hrest ?_ (exp_pos _).le).trans ?_
  · exact prod_nonneg fun h hh => by
      have := hp.pos h (mem_stages (by omega : i - 1 ≤ L) hh)
      positivity
  · rw [← exp_add, show 9 * (M : ℝ) + 9 * M = 18 * M by ring]

private theorem log_one_sub_ge {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) :
    -2 * x ≤ log (1 - x) := by
  have h' : 0 < 1 - x := by linarith
  have h := log_le_sub_one_of_pos (inv_pos.mpr h')
  rw [log_inv] at h
  have h2 : (1 - x)⁻¹ ≤ 1 + 2 * x := (inv_le_iff_one_le_mul₀ h').mpr
    (by nlinarith [mul_nonneg hx (show 0 ≤ 1 / 2 - x by linarith)])
  linarith

theorem initial_weight (hM : 1 ≤ M) (hp : Schedule L p) {b : ℕ → ℝ}
    (hb : ∀ h ∈ Icc 1 L, b h ≤ p h) :
    exp (-18 * M * L) ≤ ∏ h ∈ Icc 1 L, (1 - b h) ^ count M p L h := by
  calc
    _ = ∏ _h ∈ Icc 1 L, exp (-18 * M) := by
      rw [prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← exp_natCast_mul, mul_comm]
    _ ≤ _ := by
      refine prod_le_prod₀ (fun _ _ => (exp_pos _).le) ?_
      intro h hh
      have hhalf := hp.half h hh
      have hx : 0 < 1 - p h := by linarith
      refine le_trans ?_ (pow_le_pow_left₀ hx.le (sub_le_sub_left (hb h hh) 1) _)
      rw [← exp_log hx, ← exp_natCast_mul, exp_le_exp]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (log_one_sub_ge (hp.pos h hh).le hhalf)
        (Nat.cast_nonneg _))
      linarith only [count_mul_le hM hp le_rfl hh]

theorem distinct_cost (M : ℕ) : (M : ℝ) ^ M / M.factorial ≤ exp M :=
  pow_div_factorial_le_exp M (Nat.cast_nonneg _) M

theorem bounds (hM : 1 ≤ M) (hp : Schedule L p) (hi : i ∈ Icc 1 L)
    {b b₀ : ℕ → ℝ} {j g : ℕ → ℕ} (hb : ∀ h ∈ Icc 1 i, 0 ≤ b h ∧ b h ≤ 1)
    (hj : ∀ h ∈ Icc 1 i, j h ≤ M) (hg : ∀ h ∈ Icc 1 i, g h ≤ M)
    (hb₀ : ∀ h ∈ Icc 1 L, b₀ h ≤ p h) :
    (∀ h ∈ Icc 1 i, (count M p i h : ℝ) * p h ≤ 9 * M ∧
      (M : ℝ) / (weight (i - h) * p h) ≤ (count M p i h : ℝ) - count M p (i - 1) h - g h) ∧
    (∏ h ∈ Icc 1 i, (b h + p h) ^ j h * (1 - b h) ^ (count M p i h - g h)) ≤
      (∏ h ∈ Icc 1 i, (weight (i - h) * p h) ^ j h) *
        (∏ h ∈ Icc 1 i, (1 - b h) ^ count M p (i - 1) h) ∧
    (∑ s ∈ (occurrences M p i).powerset, ∏ x ∈ s, cost p i x.1) ≤ selectionBound M L p i ∧
    selectionBound M L p i ≤ exp (18 * M) ∧
    (weight 0 * p L) ^ M = p L ^ M ∧ (M : ℝ) ^ M / M.factorial ≤ exp M ∧
    exp (-18 * M * L) ≤ ∏ h ∈ Icc 1 L, (1 - b₀ h) ^ count M p L h := by
  have hiL := (mem_Icc.mp hi).2
  exact ⟨fun h hh => ⟨count_mul_le hM hp hiL hh, increment hM hp hiL hh (hg h hh)⟩,
    weighted_product hM hp hiL hb hj hg, selection_sum_le hp hi M, selectionBound_le hM hp hi,
    by rw [weight_zero, one_mul], distinct_cost M, initial_weight hM hp hb₀⟩

end Optimlib.AuxiliaryRows
