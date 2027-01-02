module

public import Optimlib.Analysis.PowerSchedule

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PowerGrid

open PairedSavings Real

variable {L : ℕ} {p β b : ℝ} {u φ ψ q : ℕ → ℝ}

structure Charges (L : ℕ) (p β : ℝ) (u φ ψ q : ℕ → ℝ) : Prop where
  forward_mono : ∀ i < L, φ i ≤ φ (i + 1)
  reverse_anti : ∀ i < L, ψ (i + 2) ≤ ψ (i + 1)
  label_mono : ∀ i < L, q i ≤ q (i + 1)
  prefix_bound : ∀ i < L, (φ (i + 1) - φ 0) + (q (i + 1) - q 0) + (ψ 1 - ψ (i + 2)) ≤
    3 * (β * u (i + 1) ^ p⁻¹) + 1
  suffix_bound : ∀ i < L, (φ L - φ i) + (q L - q i) + (ψ (i + 1) - ψ (L + 1)) ≤
    3 * (β * (1 - u (i + 1)) ^ p⁻¹) + 1

private theorem of_rounding (h : IsGrid p β L u) (hp : 1 < p) (hβ : 0.03 ≤ β)
    (hb : 0 ≤ b) (hb' : b ≤ β) (r : ℝ → ℝ) (hr : Monotone r)
    (hr₁ : ∀ t, r t ≤ t) (hr₂ : ∀ t, t - 0.001 ≤ r t) :
    let f := fraction p u
    let t := alphabet L β b f
    Charges L p β u (r ∘ forward β f) (r ∘ reverseExponent L p β u)
      (fun i => if i = L then t i else r (t i)) := by
  intro f t
  let V := forward β f
  let P := reverseExponent L p β u
  let Q := fun i => if i = L then t i else r (t i)
  have hs := h.payments hp hβ b hb hb'
  have hL := h.length
  have hp₀ := zero_lt_one.trans hp
  have hβ₀ := hb.trans hb'
  have hV (i : ℕ) (hi : 0 < i) : V i = β * f i + 0.04 := ite_eq_right hi.ne'
  have hV₀ : V 0 = 0 := ite_eq_left rfl
  have hV₁ : V L = β + 0.04 := by rw [hV L (by omega)]; simp [f, fraction, h.last]
  have hQ (i) : Q i ≤ t i := by unfold Q; split; exact le_rfl; exact hr₁ _
  have hQ' (i) : t i - 0.001 ≤ Q i := by
    unfold Q
    split
    · exact sub_le_self _ (by norm_num)
    · exact hr₂ _
  have ht₀ : t 0 = 0 := hs.q0
  have htL : t L = b := hs.qL
  have htV (i) (hi : 0 < i) (hi' : i ≤ L) : t i ≤ V i := by
    rw [hV i hi]
    have hx : 0 ≤ β * f i := mul_nonneg hβ₀ (Real.rpow_nonneg (h.nonneg hi') _)
    rw [show t i = alphabet L β b f i from rfl, alphabet, ite_eq_right hi.ne']
    split
    · subst i
      simp only [f, fraction, h.last, one_rpow, mul_one]
      linarith only [hb']
    dsimp only
    split <;> linarith only [hb', hx]
  have hP (i) (hi : i ≤ L) : P i = β * reverse p (u i) ^ p⁻¹ + 0.04 := ite_eq_right hi.not_gt
  have hPL : P (L+1) = 0 := ite_eq_left (Nat.lt_succ_self _)
  have hP₁ : P 1 ≤ β + 0.04 := by
    rw [hP _ (by omega)]
    apply add_le_add_left
    exact mul_le_of_le_one_right hβ₀ (rpow_le_one (reverse_nonneg hp (h.nonneg (by omega))
      (h.le_one (by omega))) (reverse_le_one hp (h.nonneg (by omega)) (h.le_one (by omega)))
      (by positivity))
  change Charges L p β u (r ∘ V) (r ∘ P) Q
  constructor
  · intro i hi
    apply hr
    rw [hV _ (Nat.succ_pos i)]
    by_cases hz : i = 0
    · rw [hz, hV₀]
      exact add_nonneg (mul_nonneg hβ₀ (rpow_nonneg (h.nonneg (by omega)) _)) (by norm_num)
    rw [hV _ (by omega)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (rpow_le_rpow (h.nonneg hi.le)
      (h.mono ⟨by omega, hi.le⟩ ⟨by omega, hi⟩ (Nat.lt_succ_self i)).le (by positivity)) hβ₀) _
  · intro i hi
    apply hr
    rw [hP (i+1) hi]
    by_cases hl : i + 1 = L
    · rw [show i + 2 = L + 1 by omega, hPL]
      exact add_nonneg (mul_nonneg hβ₀ (rpow_nonneg
        (reverse_nonneg hp (h.nonneg hi) (h.le_one hi)) _)) (by norm_num)
    rw [hP _ (by omega)]
    refine add_le_add_left (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (reverse_nonneg hp (h.nonneg (by omega)) (h.le_one (by omega))) ?_ (by positivity)) hβ₀) _
    exact (reverse_strictAntiOn hp ⟨h.nonneg hi, h.le_one hi⟩
      ⟨h.nonneg (by omega), h.le_one (by omega)⟩
      (h.mono ⟨by omega, hi⟩ ⟨by omega, by omega⟩ (by omega))).le
  · intro i hi
    have hm : t i ≤ t (i+1) := hs.mono i hi
    unfold Q
    rw [ite_eq_right hi.ne]
    split
    · exact (hr₁ _).trans hm
    · exact hr hm
  · intro i hi
    have hvp : β ≤ V (i + 1) + P (i + 2) := by
      rcases (show i + 1 ≤ L from hi).eq_or_lt with he | hl
      · rw [he, show i + 2 = L + 1 by omega, hPL, hV₁]
        linarith
      exact le_trans (by linarith only : β ≤ β + 0.03) (hs.pair _ hl)
    simp only [Function.comp_apply]
    change _ ≤ 3 * (β * f (i + 1)) + 1
    linarith only [hr₁ (V (i+1)), hr₂ (V 0), hQ (i+1), hQ' 0, hr₁ (P 1), hr₂ (P (i+2)),
      ht₀, hV₀, htV _ (Nat.succ_pos i) hi, hP₁, hvp, hV _ (Nat.succ_pos i)]
  · intro i hi
    have hpair : β + 0.03 ≤ V i + P (i+1) := hs.pair i hi
    have hgap : b - t i ≤ P (i+1) - 0.028 := hs.gap i hi
    have hright : P (i+1) ≤ β * (1 - u (i+1)) ^ p⁻¹ + 0.04 := by
      rw [hP _ hi]
      refine add_le_add_left (mul_le_mul_of_nonneg_left
        (rpow_le_rpow (reverse_nonneg hp (h.nonneg hi) (h.le_one hi)) ?_ (by positivity)) hβ₀) _
      exact sub_le_self _ (mul_nonneg (reserve_pos hp).le
        (le_min (h.nonneg hi) (sub_nonneg.mpr (h.le_one hi))))
    simp only [Function.comp_apply]
    linarith only [hr₁ (V L), hr₂ (V i), hQ L, hQ' i, hr₁ (P (i+1)), hr₂ (P (L+1)),
      htL, hV₁, hPL, hpair, hgap, hright]

theorem IsGrid.charges (h : IsGrid p β L u) (hp : 1 < p) (hβ : 0.03 ≤ β)
    (hb : 0 ≤ b) (hb' : b ≤ β) :
    Charges L p β u (forward β (fraction p u)) (reverseExponent L p β u)
      (alphabet L β b (fraction p u)) := by
  simpa only [id_eq, Function.id_comp, ite_self] using
    of_rounding h hp hβ hb hb' id monotone_id (fun _ => le_rfl)
      (fun _ => sub_le_self _ (by norm_num))

theorem IsGrid.rounded_charges (h : IsGrid p β L u) (hp : 1 < p) (hβ : 0.03 ≤ β)
    (hb : 0 ≤ b) (hb' : b ≤ β) :
    Charges L p β u (roundDown ∘ forward β (fraction p u))
      (roundDown ∘ reverseExponent L p β u) (roundedAlphabet L (alphabet L β b (fraction p u))) :=
  of_rounding h hp hβ hb hb' roundDown roundDown_mono roundDown_le roundDown_lower

end Optimlib.PowerGrid
