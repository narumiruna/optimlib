module

public import Optimlib.Analysis.PowerGrid
public import Optimlib.Analysis.PowerCost
public import Optimlib.Analysis.PowerReserve
public import Optimlib.Analysis.AlphabetSavings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PowerGrid

open Finset Real PairedSavings

variable {p β B ν : ℝ} {A L i : ℕ} {u F : ℕ → ℝ}

def scale (A L : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = L then (A : ℝ) - 1 - 100 else ((A : ℝ) - 1) * u i

def padding (A : ℕ) (p : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  reserve p / 2 * ((A : ℝ) - 1) * min (u i) (1 - u i)

def reverseScale (A L : ℕ) (p : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  (A : ℝ) - 1 - scale A L u i - 2 * padding A p u i

def fraction (p : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ := u i ^ p⁻¹

def reverseExponent (L : ℕ) (p β : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  if L < i then 0 else β * reverse p (u i) ^ p⁻¹ + 0.04

structure StageBounds (A L : ℕ) (p β : ℝ) (u F : ℕ → ℝ) (i : ℕ) : Prop where
  forward_mem : costIndex (scale A L u i) ∈ Ioc 0 A
  reverse_mem : costIndex (reverseScale A L p u i) ∈ Ioc 0 A
  forward_cost : β * fraction p u i - 0.001 < F (costIndex (scale A L u i))
  reverse_cost : β * reverse p (u i) ^ p⁻¹ - 0.001 < F (costIndex (reverseScale A L p u i))

structure Bounds (A L : ℕ) (p β : ℝ) (u F : ℕ → ℝ) : Prop where
  grid : IsGrid p β L u
  first : 500 < scale A L u 1
  last : reverseScale A L p u L = 100
  forward_mono : StrictMonoOn (scale A L u) (Set.Icc 1 L)
  padded_mono : StrictMonoOn (fun i => scale A L u i + padding A p u i) (Set.Icc 1 L)
  reverse_anti : StrictAntiOn (reverseScale A L p u) (Set.Icc 1 L)
  stage : ∀ i ∈ Ioc 0 L, StageBounds A L p β u F i
  payments : ∀ b, 0 ≤ b → b ≤ β → HasPayments L β b (fraction p u) (reverseExponent L p β u)

theorem IsGrid.payments (h : IsGrid p β L u) (hp : 1 < p) (hb : 0.03 ≤ β)
    (b : ℝ) (hb₀ : 0 ≤ b) (hb' : b ≤ β) :
    HasPayments L β b (fraction p u) (reverseExponent L p β u) := by
  have hp₀ := zero_lt_one.trans hp
  have hβ : 0 ≤ β := by linarith
  have hedge : β * u 1 ≤ 0.001 := by
    have hfirst := (le_div_iff₀ (by positivity)).mp h.first_upper
    linarith only [hfirst, h.nonneg (show 1 ≤ L from le_trans (by decide) h.length)]
  apply hasPayments (lt_of_lt_of_le (by decide) h.length) hb₀ hb' hβ
  · rw [fraction, h.zero, Real.zero_rpow (by positivity)]
  · rw [fraction, h.last, Real.one_rpow]
  · exact fun i hi j hj hij => Real.rpow_le_rpow (h.nonneg hi.2)
      (h.mono.monotoneOn hi hj hij) (by positivity)
  intro i hi
  have hle := Nat.succ_le_of_lt hi
  rw [fraction, reverseExponent, ite_eq_right hle.not_gt]
  apply pair hp hb (h.nonneg hi.le) (h.le_one hi.le) (h.nonneg hle) (h.le_one hle)
  by_cases hz : i = 0
  · subst i
    exact .inl ⟨h.zero, hedge⟩
  rcases hle.eq_or_lt with he | hlt
  · right; left
    rw [he, h.last, ← h.reflect i hi.le, show L - i = 1 by omega]
    exact ⟨rfl, hedge⟩
  exact .inr (.inr (h.adjacent i (Nat.pos_of_ne_zero hz) hlt))

private theorem reverseScale_eq (hi : i ≠ L) :
    reverseScale A L p u i = ((A : ℝ) - 1) * reverse p (u i) := by
  rw [reverseScale, scale, ite_eq_right hi, padding, reverse]
  ring

private theorem reverseScale_last (h : IsGrid p β L u) : reverseScale A L p u L = 100 := by
  simp [reverseScale, scale, padding, h.last]

private theorem interior (h : IsGrid p β L u) (hp : 1 < p)
    (hP : 0 < (A : ℝ) - 1) (hfirst : 500 < ((A : ℝ) - 1) * u 1)
    (hi : 1 ≤ i) (hi' : i < L) :
    500 < scale A L u i ∧ scale A L u i < (A : ℝ) - 1 - 100 ∧
      100 < reverseScale A L p u i := by
  have hleft (j : ℕ) (hj : 1 ≤ j) (hle : j ≤ L) : 500 < ((A : ℝ) - 1) * u j :=
    hfirst.trans_le (mul_le_mul_of_nonneg_left
      (h.mono.monotoneOn ⟨Nat.zero_le _, hj.trans hle⟩ ⟨Nat.zero_le _, hle⟩ hj) hP.le)
  have hright := hleft (L - i) (by omega) (Nat.sub_le _ _)
  rw [h.reflect i hi'.le] at hright
  have hrev : 3 / 4 * (1 - u i) ≤ reverse p (u i) := by
    have hδ := mul_le_mul_of_nonneg_left (min_le_right (u i) (1 - u i)) (reserve_pos hp).le
    unfold reverse
    linarith only [hδ, mul_le_mul_of_nonneg_right (reserve_le p) (sub_nonneg.mpr (h.le_one hi'.le))]
  rw [scale, ite_eq_right hi'.ne, reverseScale_eq hi'.ne]
  exact ⟨hleft i hi hi'.le, by linarith only [hright],
    by linarith only [hright, mul_le_mul_of_nonneg_left hrev hP.le]⟩

private theorem orders (h : IsGrid p β L u) (hp : 1 < p)
    (hP : 0 < (A : ℝ) - 1) (hfirst : 500 < ((A : ℝ) - 1) * u 1) :
    StrictMonoOn (scale A L u) (Set.Icc 1 L) ∧ StrictAntiOn (reverseScale A L p u) (Set.Icc 1 L) := by
  suffices ∀ i ∈ Set.Icc 1 L, ∀ j ∈ Set.Icc 1 L, i < j →
      scale A L u i < scale A L u j ∧ reverseScale A L p u j < reverseScale A L p u i from
    ⟨fun i hi j hj hij => (this i hi j hj hij).1, fun i hi j hj hij => (this i hi j hj hij).2⟩
  intro i hi j hj hij
  have hil := hij.trans_le hj.2
  rcases hj.2.eq_or_lt with he | hjl
  · subst j
    obtain ⟨-, hs, hr⟩ := interior h hp hP hfirst hi.1 hil
    rw [reverseScale_last h, show scale A L u L = _ from ite_eq_left rfl]
    exact ⟨hs, hr⟩
  have huv := h.mono ⟨Nat.zero_le i, hi.2⟩ ⟨Nat.zero_le j, hj.2⟩ hij
  rw [scale, scale, ite_eq_right hil.ne, ite_eq_right hjl.ne, reverseScale_eq hil.ne, reverseScale_eq hjl.ne]
  exact ⟨mul_lt_mul_of_pos_left huv hP, mul_lt_mul_of_pos_left (reverse_strictAntiOn hp
    ⟨h.nonneg hi.2, h.le_one hi.2⟩ ⟨h.nonneg hj.2, h.le_one hj.2⟩ huv) hP⟩

theorem IsGrid.bounds (h : IsGrid p β L u) (hB : 1000000000000000 ≤ B) (hp : 1 < p)
    (hp' : p ≤ 2) (hb : 0.03 ≤ β) (ht : B * β ^ p ≤ (A : ℝ)) (hν : ν ≤ 0.00001)
    (hF : ∀ t ∈ Ioc 0 A, β * ((t : ℝ) / A) ^ p⁻¹ - ν ≤ F t) : Bounds A L p β u F := by
  have hl := h.length
  have hfirst := first_scale hB hp.le hp' hb ht h.first_lower
  have hP : 0 < (A : ℝ) - 1 := pos_of_mul_pos_left (by linarith only [hfirst] :
    0 < ((A : ℝ) - 1) * u 1) (h.nonneg (by omega))
  obtain ⟨hf, hr⟩ := orders h hp hP hfirst
  have hs : 500 < scale A L u 1 := by rw [scale, ite_eq_right (by omega)]; exact hfirst
  refine ⟨h, hs, reverseScale_last h, hf, ?_, hr, ?_, h.payments hp hb⟩
  · intro i hi j hj hij
    have he := hr hi hj hij
    unfold reverseScale at he
    dsimp only
    linarith only [he, hf hi hj hij]
  intro i hi
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  have hmem : i ∈ Set.Icc 1 L := ⟨hi₀, hiL⟩
  have hpad : 0 ≤ padding A p u i :=
    mul_nonneg (mul_nonneg (div_nonneg (reserve_pos hp).le zero_le_two) hP.le)
      (le_min (h.nonneg hiL) (sub_nonneg.mpr (h.le_one hiL)))
  have hfront := hs.trans_le (hf.monotoneOn ⟨le_rfl, by omega⟩ hmem hi₀)
  have hback : 100 ≤ reverseScale A L p u i :=
    (reverseScale_last (A := A) h).ge.trans (hr.antitoneOn hmem ⟨by omega, le_rfl⟩ hiL)
  have hsum : scale A L u i + reverseScale A L p u i ≤ (A : ℝ) - 1 := by
    unfold reverseScale
    linarith only [hpad]
  have hrev := reverse_le_one hp (h.nonneg hiL) (h.le_one hiL)
  obtain ⟨hfm, hfc⟩ := costIndex_bounds (h.le_one hiL) (by linarith only [hfront] : 100 ≤ scale A L u i)
    (by linarith only [hback, hsum] : scale A L u i ≤ (A : ℝ)) (by
      rw [scale]; split
      · subst i; rw [h.last]; linarith
      · linarith)
  obtain ⟨hrm, hrc⟩ := costIndex_bounds hrev hback
    (by linarith only [hfront, hsum] : reverseScale A L p u i ≤ (A : ℝ)) (by
      rcases hiL.eq_or_lt with he | he
      · subst i; rw [h.last]; norm_num [reverse]; linarith only [hback]
      · rw [reverseScale_eq he.ne]; linarith)
  exact ⟨hfm, hrm, cost_lower hB hp.le hp' hb ht hν hF hfm (h.nonneg hiL) hfc,
    cost_lower hB hp.le hp' hb ht hν hF hrm (reverse_nonneg hp (h.nonneg hiL) (h.le_one hiL)) hrc⟩

end Optimlib.PowerGrid
