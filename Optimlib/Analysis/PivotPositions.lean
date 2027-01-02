module

public import Optimlib.Analysis.PairedPivot

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.PairedPivot

open Finset SharedMeasurements

variable {n : ℕ} {R F F' z z' δ δ' : ℝ} {a d : Fin n → ℝ}

def positions (a d : Fin n → ℝ) (R F z : ℝ) : ℕ :=
  ∑ i ∈ kept d z, (n - i.val - (large a R F z (d i)).card)

theorem kept_subset (d : Fin n → ℝ) (h : z' ≤ z) : kept d z ⊆ kept d z' :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hi).2⟩

theorem large_subset (a : Fin n → ℝ) (hF : 0 ≤ F) (hd : δ' ≤ δ) :
    large a R F z δ ⊆ large a R F z δ' := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _, lt_of_le_of_lt (by gcongr) (mem_filter.mp hi).2⟩

theorem large_initial (ha : Antitone a) (hz : 0 < z) {i j : Fin n} (hi : i ∈ large a R F z δ)
    (hj : j ≤ i) : j ∈ large a R F z δ :=
  mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.trans_le
    (mul_le_mul_of_nonneg_right (ha hj) hz.le)⟩

theorem positions_mono (a : Fin n → ℝ) (hd : ∀ i, 0 < d i)
    (hz : 0 < z') (hz' : z' ≤ z) (h : F * z' ≤ F' * z) :
    positions a d R F z ≤ positions a d R F' z' := by
  unfold positions
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (kept_subset d hz'))
  intro i _
  refine Nat.sub_le_sub_left (card_le_card ?_) _
  intro j hj
  refine mem_filter.mpr ⟨mem_univ _, lt_of_mul_lt_mul_right ?_ hz.le⟩
  have h₁ := mul_lt_mul_of_pos_right (mem_filter.mp hj).2 (hz.trans_le hz')
  have h₂ := mul_le_mul_of_nonneg_left h (mul_nonneg (hd i).le (by positivity : 0 ≤ R ^ 20))
  linarith only [h₁, h₂]

theorem positions_le (a d : Fin n → ℝ) (R F z : ℝ) : positions a d R F z ≤ n ^ 2 := by
  calc
    _ ≤ ∑ _ ∈ kept d z, n := sum_le_sum fun i _ => by omega
    _ ≤ ∑ _ : Fin n, n := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by simp [sq]

private theorem triangle (k : Fin n) :
    ∑ i ∈ Iic k, (k.val + 1 - i.val) = (k.val + 1) * (k.val + 1 + 1) / 2 := by
  have he : (Iic k).image Fin.val = range (k.val + 1) := by
    ext i
    rw [mem_range, mem_image]
    exact ⟨fun ⟨j, hj, e⟩ => e ▸ Nat.lt_succ_of_le (Fin.le_def.mp (mem_Iic.mp hj)),
      fun h => ⟨⟨i, h.trans_le k.isLt⟩, mem_Iic.mpr (Nat.le_of_lt_succ h), rfl⟩⟩
  rw [sum_tsub_distrib (Iic k) (f := fun _ => k.val + 1) (g := Fin.val)
    (fun x hx => Nat.le_succ_of_le (Fin.le_def.mp (mem_Iic.mp hx))),
    sum_const, smul_eq_mul, Fin.card_Iic, ← sum_image (f := fun i : ℕ => i) Fin.val_injective.injOn, he]
  have h := sum_range_id_mul_two (k.val + 1)
  rw [Nat.add_sub_cancel] at h
  have he' : (k.val + 1) * (k.val + 1 + 1) + (k.val + 1) * k.val =
      (k.val + 1) * (k.val + 1) * 2 := by ring
  omega

theorem positions_lower (hd : Antitone d) (hF : 0 ≤ F)
    (h : ∀ l ∈ kept d z, (large a R F z (d l)).card + (l.val + 1) ≤ n) :
    (kept d z).card * ((kept d z).card + 1) / 2 ≤ positions a d R F z := by
  rcases (kept d z).eq_empty_or_nonempty with he | he
  · simp [he]
  let k := (kept d z).max' he
  have hk : k ∈ kept d z := max'_mem _ _
  have hi : kept d z = Iic k := by
    ext i
    exact ⟨fun h => mem_Iic.mpr (le_max' _ _ h), fun h => mem_filter.mpr ⟨mem_univ i,
      (mem_filter.mp hk).2.trans (hd (mem_Iic.mp h))⟩⟩
  unfold positions
  rw [hi, Fin.card_Iic, ← triangle k]
  refine sum_le_sum fun i h' => ?_
  have hc := card_le_card (large_subset (R := R) (z := z) a hF (hd (mem_Iic.mp h')))
  have hb := h k hk
  omega

variable {S Y H U B₀ B G : Matrix (Fin n) (Fin n) ℝ} {hB : B.PosDef}
  {σ : Equiv.Perm (Fin n)} {q : ℝ}

theorem Stage.position_bounds (h : Stage S Y H B₀ B R F z q) (ha : B₀.PosSemidef)
    (hb : IsFactorization hB G R) (hf : Factors H U σ d R) :
    let r := (kept d z).card
    let J := positions (spectrumDesc ha) d R F z
    r * (r + 1) / 2 ≤ J ∧ J ≤ n ^ 2 ∧
      ∀ l ∈ kept d z, (large (spectrumDesc ha) R F z (d l)).card + (l.val + 1) ≤ n :=
  have hh := fun l hl => (h.right_inverse ha hb hf (l := l) hl).1
  ⟨positions_lower hf.antitone (zero_le_one.trans h.reserve) hh, positions_le _ _ _ _ _, hh⟩

end Optimlib.PairedPivot
