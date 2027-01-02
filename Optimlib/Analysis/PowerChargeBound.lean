module

public import Optimlib.Analysis.PowerCharges
public import Optimlib.Analysis.PowerTail
import Optimlib.Analysis.TailCharge

@[expose] public section

set_option autoImplicit false

namespace Optimlib.PowerGrid

open PairedSavings Finset Real

variable {L A : ℕ} {p β w P : ℝ} {u φ ψ q a g : ℕ → ℝ}

noncomputable def gap (P p : ℝ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  reserve p / 2 * P * min (u i) (1 - u i)

private theorem selected_sum_le (h : IsGrid p β L u) (hc : Charges L p β u φ ψ q)
    (hp : 1 < p) (hβ : 0 ≤ β) (hP : β ^ p ≤ P) (hw : 1 ≤ w) :
    let z := fun i => φ i + q i - ψ (i+1)
    (∑ i ∈ range L with gap P p u (i+1) < w, (z (i+1) - z i)) ≤ 14 / reserve p * w := by
  intro z
  have hk := reserve_pos hp
  have hw₀ := zero_lt_one.trans_le hw
  have h₁ : 1 ≤ w / reserve p := (le_div_iff₀ hk).mpr (by linarith only [hw, reserve_le p])
  have h₂ : 2 * w / reserve p = 2 * (w / reserve p) := mul_div_assoc _ _ _
  have hz (i) (hi : i < L) : z i ≤ z (i+1) :=
    sub_le_sub (add_le_add (hc.forward_mono i hi) (hc.label_mono i hi)) (hc.reverse_anti i hi)
  rw [div_mul_eq_mul_div, mul_div_assoc, show (14 : ℝ) = 2 * 7 by norm_num, mul_assoc]
  refine tail_charge_le (by positivity) hz (filter_subset _ _) fun i hi => ?_
  obtain ⟨hi, hg⟩ := mem_filter.mp hi
  have hiL := mem_range.mp hi
  have hu := h.nonneg hiL
  have hv := sub_nonneg.mpr (h.le_one hiL)
  have ht := tail_power hp hβ hP hw (le_min hu hv) hg
  rw [h₂] at ht
  unfold z
  rcases le_total (u (i + 1)) (1 - u (i + 1)) with he | he
  · left
    rw [min_eq_left he] at ht
    linarith only [ht, h₁, hc.prefix_bound i hiL]
  right
  rw [min_eq_right he] at ht
  linarith only [ht, h₁, hc.suffix_bound i hiL]

theorem Charges.entry_le (hc : Charges L p β u φ ψ q) (h : IsGrid p β L u)
    (hp : 1 < p) (hβ : 0 ≤ β) (hP : β ^ p ≤ P)
    (ha : ∀ i < L, gap P p u (i+1) ≤ a (i+1)) (hg : ∀ i < L, gap P p u (i+1) ≤ g (i+1))
    (hw : w = 0 ∨ 1 ≤ w) :
    (∑ i ∈ range L with a (i+1) < w, (φ (i+1) - φ i)) +
    (∑ i ∈ range L with g (i+1) < w, (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤
      14 / reserve p * w := by
  let T := (range L).filter fun i => gap P p u (i+1) < w
  have hsub (d : ℕ → ℝ) (hd : ∀ i < L, gap P p u (i+1) ≤ d (i+1)) :
      (range L).filter (fun i => d (i+1) < w) ⊆ T := by
    intro i hi
    obtain ⟨hi, hi'⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, (hd i (mem_range.mp hi)).trans_lt hi'⟩
  have hlt (i) (hi : i ∈ T) := mem_range.mp (mem_filter.mp hi).1
  refine le_trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg (hsub a ha) (fun i hi _ =>
      sub_nonneg.mpr (hc.forward_mono i (hlt i hi))))
    (sum_le_sum_of_subset_of_nonneg (hsub g hg) (fun i hi _ =>
      add_nonneg (sub_nonneg.mpr (hc.reverse_anti i (hlt i hi)))
        (sub_nonneg.mpr (hc.label_mono i (hlt i hi)))))) ?_
  rcases hw with rfl | hw
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have hu := h.nonneg (hlt i hi)
      have hv := sub_nonneg.mpr (h.le_one (hlt i hi))
      exact (mem_filter.mp hi).2.not_ge (mul_nonneg
        (mul_nonneg (div_nonneg (reserve_pos hp).le zero_le_two)
          ((rpow_nonneg hβ _).trans hP)) (le_min hu hv))
    simp [ht]
  rw [← sum_add_distrib]
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (selected_sum_le h hc hp hβ hP hw)
  dsimp
  ring

theorem Charges.total_le {ι : Type*} {S : Finset ι} {w : ι → ℝ}
    (hc : Charges L p β u φ ψ q) (h : IsGrid p β L u)
    (hp : 1 < p) (hβ : 0 ≤ β) (hP : β ^ p ≤ P)
    (ha : ∀ i < L, gap P p u (i+1) ≤ a (i+1)) (hg : ∀ i < L, gap P p u (i+1) ≤ g (i+1))
    (hw : ∀ j ∈ S, w j = 0 ∨ 1 ≤ w j) :
    (∑ i ∈ range L, (#{j ∈ S | a (i+1) < w j} : ℝ) * (φ (i+1) - φ i)) +
    (∑ i ∈ range L, (#{j ∈ S | g (i+1) < w j} : ℝ) *
      (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤ 14 * ((∑ j ∈ S, w j) / reserve p) := by
  rw [← mul_div_assoc, ← div_mul_eq_mul_div]
  exact coefficient_charge_le (a := fun i => a (i+1)) (g := fun i => g (i+1))
    (fun j hj => hc.entry_le h hp hβ hP ha hg (hw j hj))

theorem Charges.pair_le (hc : Charges L p β u φ ψ q) (h : IsGrid p β L u)
    (hp : 1 < p) (hβ : 0 ≤ β) (hP : β ^ p ≤ P)
    (ha : ∀ i < L, gap P p u (i+1) ≤ a (i+1)) (hg : ∀ i < L, gap P p u (i+1) ≤ g (i+1))
    (hw : w = 0 ∨ 1 ≤ w) :
    (∑ i ∈ range L with a (i+1) < w, (φ (i+1) - φ i)) +
    (∑ i ∈ range L with g (i+1) < w, (ψ (i+1) - ψ (i+2))) ≤ 14 / reserve p * w := by
  refine le_trans (add_le_add le_rfl (sum_le_sum fun i hi => ?_))
    (hc.entry_le h hp hβ hP ha hg hw)
  exact le_add_of_nonneg_right (sub_nonneg.mpr (hc.label_mono i (mem_range.mp (mem_filter.mp hi).1)))

theorem Charges.alphabet_le (hc : Charges L p β u φ ψ q) (h : IsGrid p β L u)
    (hp : 1 < p) (hβ : 0 ≤ β) (hP : β ^ p ≤ P)
    (hg : ∀ i < L, gap P p u (i+1) ≤ g (i+1)) (hw : w = 0 ∨ 1 ≤ w) :
    (∑ i ∈ range L with g (i+1) < w, (q (i+1) - q i)) ≤ 14 / reserve p * w := by
  refine le_trans (le_add_of_nonneg_of_le ?_ (sum_le_sum fun i hi => ?_))
    (hc.entry_le h hp hβ hP hg hg hw)
  · exact sum_nonneg fun i hi => sub_nonneg.mpr (hc.forward_mono i (mem_range.mp (mem_filter.mp hi).1))
  · exact le_add_of_nonneg_left (sub_nonneg.mpr (hc.reverse_anti i (mem_range.mp (mem_filter.mp hi).1)))

theorem gap_le_sub (h : IsGrid p β L u) (hP : 0 ≤ P) {i : ℕ} (hi : i ≤ L)
    {s : ℝ} (hs : s ≤ P * u i) : gap P p u i ≤ P - s := by
  calc
    _ ≤ 1 * P * (1 - u i) := by
      have hm := le_min (h.nonneg hi) (sub_nonneg.mpr (h.le_one hi))
      exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [reserve_le p]) hP)
        (min_le_right _ _) hm (by simpa using hP)
    _ ≤ _ := by linarith only [hs]

theorem gap_le_remaining (h : IsGrid p β L u) (hA : 0 ≤ (A : ℝ) - 1) (i : ℕ) (hi : i ≤ L) :
    padding A p u i ≤ (A : ℝ) - 1 - scale A L u i := by
  apply gap_le_sub h hA hi
  rw [scale]
  split
  · subst i
    rw [h.last]
    linarith
  · exact le_rfl

end Optimlib.PowerGrid
