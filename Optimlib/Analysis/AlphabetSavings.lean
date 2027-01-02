module

public import Optimlib.Analysis.PairedSavings
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PairedSavings

noncomputable def forward (β : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else β * f i + 0.04

noncomputable def alphabet (L : ℕ) (β b : ℝ) (f : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else if i = L then b else
    let x := b - β * (1 - f i) - 0.001
    if 0.001 ≤ x then x else 0

structure HasPayments (L : ℕ) (β b : ℝ) (f ψ : ℕ → ℝ) : Prop where
  q0 : alphabet L β b f 0 = 0
  mono : ∀ i < L, alphabet L β b f i ≤ alphabet L β b f (i + 1)
  qL : alphabet L β b f L = b
  gap_bounds : ∀ i < L, b - alphabet L β b f i ≤ β * (1 - f i) + 0.002 ∧
    β * (1 - f i) + 0.002 ≤ ψ (i + 1) - 0.028
  gap : ∀ i < L, b - alphabet L β b f i ≤ ψ (i + 1) - 0.028
  pair : ∀ i < L, β + 0.03 ≤ forward β f i + ψ (i + 1)
  last : β + 0.04 ≤ forward β f L
  rounded_gaps : (∀ i < L, β + 0.028 ≤ roundDown (forward β f i) + roundDown (ψ (i + 1))) ∧
    β + 0.039 ≤ roundDown (forward β f L) ∧
    ∀ i < L, b - roundedAlphabet L (alphabet L β b f) i ≤ roundDown (ψ (i + 1)) - 0.026
  positive_le : ∀ i < L, 0 < alphabet L β b f i → alphabet L β b f i ≤ b - 0.001

variable {L : ℕ} {β b : ℝ} {f ψ : ℕ → ℝ}

theorem hasPayments (hL : 0 < L) (hb : 0 ≤ b) (hb' : b ≤ β) (hβ : 0 ≤ β)
    (h0 : f 0 = 0) (h1 : f L = 1) (hmono : MonotoneOn f (Set.Icc 0 L))
    (hψ : ∀ i < L, β * (1 - f i) + 0.03 ≤ ψ (i + 1)) : HasPayments L β b f ψ := by
  let x (i : ℕ) := b - β * (1 - f i) - 0.001
  have hx : MonotoneOn x (Set.Icc 0 L) := by
    intro i hi j hj hij
    exact sub_le_sub_right (sub_le_sub_left (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hmono hi hj hij) 1) hβ) b) _
  have hbefore (i : ℕ) (hi : i < L) :
      alphabet L β b f i = if 0.001 ≤ x i then x i else 0 := by
    rw [alphabet, ite_eq_right hi.ne]
    by_cases hi0 : i = 0
    · subst i
      have h : x 0 < 0.001 := by
        simp only [x, h0, sub_zero, mul_one]
        linarith only [hb']
      rw [ite_eq_left rfl, ite_eq_right h.not_ge]
    · rw [ite_eq_right hi0]
  have hpos (i : ℕ) (hi : i < L) :
      0 < alphabet L β b f i → alphabet L β b f i ≤ b - 0.001 := by
    rw [hbefore i hi]
    split
    · intro _
      exact (hx ⟨Nat.zero_le _, hi.le⟩ ⟨hL.le, le_rfl⟩ hi.le).trans_eq (by simp [x, h1])
    · simp
  have hqL : alphabet L β b f L = b := by simp [alphabet, hL.ne']
  have hq (i : ℕ) (hi : i < L) : alphabet L β b f i ≤ alphabet L β b f (i + 1) := by
    rcases (show i + 1 ≤ L from hi).lt_or_eq with hj | hj
    · rw [hbefore i hi, hbefore (i + 1) hj]
      have h := hx ⟨Nat.zero_le i, hi.le⟩ ⟨Nat.zero_le _, hj.le⟩ (Nat.le_succ i)
      split_ifs <;> linarith
    · rw [hj, hqL]
      rcases le_or_gt (alphabet L β b f i) 0 with hn | hp
      · exact hn.trans hb
      · exact (hpos i hi hp).trans (sub_le_self _ (by norm_num))
  have hbounds (i : ℕ) (hi : i < L) : b - alphabet L β b f i ≤ β * (1 - f i) + 0.002 ∧
      β * (1 - f i) + 0.002 ≤ ψ (i + 1) - 0.028 := by
    refine ⟨?_, by linarith only [hψ i hi]⟩
    rw [hbefore i hi]
    dsimp [x]
    split <;> linarith
  have hgap (i : ℕ) (hi : i < L) := (hbounds i hi).1.trans (hbounds i hi).2
  have hpair (i : ℕ) (hi : i < L) : β + 0.03 ≤ forward β f i + ψ (i + 1) := by
    unfold forward
    split
    · subst i
      simpa [h0] using hψ 0 hi
    · linarith only [hψ i hi]
  have hlast : β + 0.04 ≤ forward β f L := by simp [forward, hL.ne', h1]
  exact ⟨by simp [alphabet], hq, hqL, hbounds, hgap, hpair, hlast,
    rounded_gaps hpair hlast hgap, hpos⟩

end Optimlib.PairedSavings
