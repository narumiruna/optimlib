module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedSavings

open Finset

noncomputable def netCharge (L : ℕ) (D q ψ : ℕ → ℝ) (m : ℝ) : ℝ :=
  (∑ i ∈ range L, D (i + 1) * (q (i + 1) - q i)) -
    ∑ i ∈ range L, max (D (i + 1) - m) 0 * (ψ (i + 1) - ψ (i + 2))

variable {L : ℕ} {D q ψ : ℕ → ℝ} {m b δ β e V err : ℝ}

private theorem sum_mul_sub_le {f g : ℕ → ℝ} (hL : 0 < L) (hf₁ : 0 ≤ f 1)
    (hf : ∀ i, 0 < i → i < L → f i ≤ f (i + 1)) (hg : ∀ i < L, 0 ≤ g i) :
    ∑ i ∈ range L, f (i + 1) * (g (i + 1) - g i) ≤ f L * g L := by
  induction L with
  | zero => exact (Nat.lt_irrefl _ hL).elim
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hn : n = 0
    · subst n
      rw [sum_range_zero, zero_add, mul_sub]
      exact sub_le_self _ (mul_nonneg hf₁ (hg 0 hL))
    have hn' := Nat.pos_of_ne_zero hn
    have hsum := ih hn' (fun i hi hin => hf i hi (Nat.lt_succ_of_lt hin))
      (fun i hin => hg i (Nat.lt_succ_of_lt hin))
    have hstep := mul_le_mul_of_nonneg_right (hf n hn' (Nat.lt_succ_self n))
      (hg n (Nat.lt_succ_self n))
    rw [mul_sub]
    linarith only [hsum, hstep]

theorem netCharge_le (hL : 0 < L) (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1))
    (hq₀ : q 0 = 0) (hq : ∀ i < L, q i ≤ q (i + 1)) (hqb : q L = b)
    (hψ : ψ (L + 1) = 0) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - δ) :
    netCharge L D q ψ m ≤ m * b - δ * max (D L - m) 0 := by
  let f (i : ℕ) := max (D i - m) 0
  let g (i : ℕ) := ψ (i + 1) - δ - (b - q i)
  have hsum := sum_mul_sub_le (f := f) (g := g) hL (le_max_right _ _)
    (fun i hi hiL => max_le_max_right 0 (sub_le_sub_right (hD i hi hiL) m))
    (fun i hi => sub_nonneg.mpr (hgap i hi))
  unfold netCharge
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range L, (m * (q (i + 1) - q i) + f (i + 1) * (g (i + 1) - g i)) := by
      refine sum_le_sum fun i hi => ?_
      have h := mul_le_mul_of_nonneg_right (le_max_left (D (i + 1) - m) 0)
        (sub_nonneg.mpr (hq i (mem_range.mp hi)))
      dsimp [g, f]
      linarith only [h]
    _ ≤ m * (q L - q 0) + f L * g L := by
      rw [sum_add_distrib, ← mul_sum, sum_range_sub]
      exact add_le_add_right hsum _
    _ = _ := by simp [g, f, hqb, hq₀, hψ, mul_comm δ, sub_eq_add_neg]

theorem exact_netCharge_le (hL : 0 < L) (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1))
    (hq₀ : q 0 = 0) (hq : ∀ i < L, q i ≤ q (i + 1)) (hqb : q L = b)
    (hψ : ψ (L + 1) = 0) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028) :
    netCharge L D q ψ m ≤ m * b - 0.028 * max (D L - m) 0 :=
  netCharge_le hL hD hq₀ hq hqb hψ hgap

theorem exponent_le (hL : 0 < L) (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1))
    (hq₀ : q 0 = 0) (hq : ∀ i < L, q i ≤ q (i + 1)) (hqb : q L = b)
    (hψ : ψ (L + 1) = 0) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028)
    (hm : 0 ≤ m) (hb : b ≤ β - 0.029 * e) (hV : m * (β + 0.04) - err ≤ V) :
    netCharge L D q ψ m - V ≤
      -0.029 * e * m - 0.04 * m - 0.028 * max (D L - m) 0 + err := by
  linarith only [exact_netCharge_le (m := m) hL hD hq₀ hq hqb hψ hgap,
    mul_le_mul_of_nonneg_left hb hm, hV]

noncomputable def roundDown (x : ℝ) : ℝ := (⌊1000 * x⌋ : ℝ) / 1000

noncomputable def roundedAlphabet (L : ℕ) (q : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = L then q i else roundDown (q i)

theorem roundDown_mono : Monotone roundDown := by
  intro a b hab
  exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
    (mul_le_mul_of_nonneg_left hab (by norm_num)))) (by norm_num)

theorem roundDown_le (x : ℝ) : roundDown x ≤ x := by
  unfold roundDown
  linarith only [Int.floor_le (1000 * x)]

theorem roundDown_lower (x : ℝ) : x - 0.001 ≤ roundDown x := by
  unfold roundDown
  linarith only [Int.lt_floor_add_one (1000 * x)]

private theorem rounded_gap (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028) :
    ∀ i < L, b - roundedAlphabet L q i ≤ roundDown (ψ (i + 1)) - 0.026 := by
  intro i hi
  rw [roundedAlphabet, ite_eq_right hi.ne]
  linarith only [hgap i hi, roundDown_lower (q i), roundDown_lower (ψ (i + 1))]

theorem rounded_gaps {φ : ℕ → ℝ} (hpair : ∀ i < L, β + 0.03 ≤ φ i + ψ (i + 1))
    (hφ : β + 0.04 ≤ φ L) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028) :
    (∀ i < L, β + 0.028 ≤ roundDown (φ i) + roundDown (ψ (i + 1))) ∧
    β + 0.039 ≤ roundDown (φ L) ∧
    ∀ i < L, b - roundedAlphabet L q i ≤ roundDown (ψ (i + 1)) - 0.026 := by
  refine ⟨?_, ?_, rounded_gap hgap⟩
  · intro i hi
    linarith only [hpair i hi, roundDown_lower (φ i), roundDown_lower (ψ (i + 1))]
  · linarith only [hφ, roundDown_lower (φ L)]

theorem rounded_netCharge_le (hL : 0 < L) (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1))
    (hq₀ : q 0 = 0) (hq : ∀ i < L, q i ≤ q (i + 1)) (hqb : q L = b)
    (hψ : ψ (L + 1) = 0) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028) :
    netCharge L D (roundedAlphabet L q) (roundDown ∘ ψ) m ≤
      m * b - 0.026 * max (D L - m) 0 := by
  apply netCharge_le hL hD
  · simp [roundedAlphabet, hL.ne, hq₀, roundDown]
  · intro i hi
    rw [roundedAlphabet, ite_eq_right hi.ne, roundedAlphabet]
    split
    · unfold roundDown
      linarith only [Int.floor_le (1000 * q i), hq i hi]
    · unfold roundDown
      exact div_le_div_of_nonneg_right (Int.cast_le.mpr (Int.floor_mono
        (mul_le_mul_of_nonneg_left (hq i hi) (by norm_num)))) (by norm_num)
  · simp [roundedAlphabet, hqb]
  · simp [hψ, roundDown]
  · exact rounded_gap hgap

theorem rounded_exponent_le (hL : 0 < L)
    (hD : ∀ i, 0 < i → i < L → D i ≤ D (i + 1))
    (hq₀ : q 0 = 0) (hq : ∀ i < L, q i ≤ q (i + 1)) (hqb : q L = b)
    (hψ : ψ (L + 1) = 0) (hgap : ∀ i < L, b - q i ≤ ψ (i + 1) - 0.028)
    (hm : 0 ≤ m) (he : 0 ≤ e) (hb : b ≤ β - 0.029 * e) (hV : m * (β + 0.039) - err ≤ V) :
    netCharge L D (roundedAlphabet L q) (roundDown ∘ ψ) m - V ≤
      -0.026 * e * m - 0.026 * max (D L - m) 0 + err := by
  linarith only [rounded_netCharge_le (m := m) hL hD hq₀ hq hqb hψ hgap,
    mul_le_mul_of_nonneg_left hb hm, hV, mul_nonneg he hm, hm]

variable {α ι : Type*} {S : Finset α} {T : Finset ι} {w c : α → ℝ} {a g v p : ι → ℝ} {C : ℝ}

private theorem sum_threshold_charge_eq :
    (∑ i ∈ T, (∑ h ∈ S with a i < w h, c h) * v i) =
      ∑ h ∈ S, c h * ∑ i ∈ T with a i < w h, v i := by
  simp_rw [sum_mul, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]

theorem weighted_charge_le (hc : ∀ h ∈ S, 0 ≤ c h)
    (hloss : ∀ h ∈ S, (∑ i ∈ T with a i < w h, v i) + (∑ i ∈ T with g i < w h, p i) ≤
      C * w h) :
    (∑ i ∈ T, (∑ h ∈ S with a i < w h, c h) * v i) +
      (∑ i ∈ T, (∑ h ∈ S with g i < w h, c h) * p i) ≤ C * ∑ h ∈ S, c h * w h := by
  rw [sum_threshold_charge_eq, sum_threshold_charge_eq, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun h hh => ?_
  rw [← mul_add, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (hloss h hh) (hc h hh)

theorem coefficient_charge_le
    (hloss : ∀ h ∈ S, (∑ i ∈ T with a i < w h, v i) + (∑ i ∈ T with g i < w h, p i) ≤
      C * w h) :
    (∑ i ∈ T, (#{h ∈ S | a i < w h} : ℝ) * v i) +
      (∑ i ∈ T, (#{h ∈ S | g i < w h} : ℝ) * p i) ≤ C * ∑ h ∈ S, w h := by
  simpa using weighted_charge_le (c := fun _ => 1) (fun _ _ => zero_le_one) hloss

end Optimlib.PairedSavings
