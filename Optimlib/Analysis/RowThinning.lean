module

public import Optimlib.Analysis.AuxiliaryRows
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Real

namespace Optimlib.AuxiliaryRows

private theorem select_stages {L : ℕ} (hL : 1 ≤ L) (P : ℕ → Prop) :
    ∃ (r : ℕ) (t : ℕ → ℕ), 1 ≤ r ∧ r ≤ L ∧ t 0 = 0 ∧
      StrictMonoOn t (Set.Icc 0 r) ∧ (∀ i ∈ Icc 1 r, t i ∈ Icc 1 L) ∧
      (1 < r → ∀ i ∈ Icc 1 r, P (t i)) ∧ ∀ i ∈ Icc 1 L, P i → i ∈ (Icc 1 r).image t := by
  classical
  let a := (Icc 1 L).filter P
  obtain ⟨s, hs, hsub, hgood, ha⟩ : ∃ s : Finset ℕ, s.Nonempty ∧ s ⊆ Icc 1 L ∧
      (1 < s.card → ∀ i ∈ s, P i) ∧ a ⊆ s := by
    by_cases h : a.Nonempty
    · exact ⟨a, h, filter_subset _ _, fun _ _ hi => (mem_filter.mp hi).2, Subset.rfl⟩
    · exact ⟨{L}, singleton_nonempty _, singleton_subset_iff.mpr (mem_Icc.mpr ⟨hL, le_rfl⟩),
        by simp, by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _⟩
  let t (i : ℕ) := if hi : 1 ≤ i ∧ i ≤ s.card then
    s.orderEmbOfFin rfl ⟨i - 1, by omega⟩ else 0
  have ht0 : t 0 = 0 := by simp [t]
  have ht (i : ℕ) (hi : i ∈ Icc 1 s.card) : t i ∈ s := by
    unfold t
    rw [dite_eq_left (mem_Icc.mp hi)]
    exact orderEmbOfFin_mem _ _ _
  have hmono : StrictMonoOn t (Set.Icc 0 s.card) := by
    intro i hi j hj hij
    have hj' : 1 ≤ j ∧ j ≤ s.card := ⟨Nat.one_le_of_lt hij, hj.2⟩
    by_cases hz : i = 0
    · rw [hz, ht0]
      exact (mem_Icc.mp (hsub (ht j (mem_Icc.mpr hj')))).1
    unfold t
    rw [dite_eq_left (And.intro (Nat.one_le_iff_ne_zero.mpr hz) hi.2), dite_eq_left hj']
    exact (s.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))
  have hr := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hr
  refine ⟨s.card, t, card_pos.mpr hs, hr, ht0, hmono, fun i hi => hsub (ht i hi),
    fun h i hi => hgood h _ (ht i hi), ?_⟩
  have him : (Icc 1 s.card).image t = s := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr ht) ?_
    rw [card_image_of_injOn, Nat.card_Icc, Nat.add_sub_cancel]
    rw [coe_Icc]
    exact (hmono.mono (Set.Icc_subset_Icc_left (Nat.zero_le _))).injOn
  rw [him]
  exact fun _ hi h => ha (mem_filter.mpr ⟨hi, h⟩)

private theorem omitted_stage {L M d : ℕ} {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : y / x ≤ ((L : ℝ) + 1) ^ 4) :
    1 ≤ exp (4 * M * (L : ℝ)) * (x / y) ^ (M - d) := by
  rw [← inv_le_iff_one_le_mul₀ (by positivity), ← inv_pow, inv_div]
  calc
    _ ≤ (((L : ℝ) + 1) ^ 4) ^ M :=
      (pow_le_pow_left₀ (by positivity) h _).trans
        (pow_le_pow_right₀ (one_le_pow₀ (by simp)) (Nat.sub_le M d))
    _ ≤ (exp L ^ 4) ^ M := by gcongr; exact add_one_le_exp _
    _ = _ := by
      rw [← exp_natCast_mul, ← exp_natCast_mul]
      congr 1
      push_cast
      ring

theorem exists_thinning {L : ℕ} {p : ℕ → ℝ}
    (hL : 1 ≤ L) (hzero : p 0 = 1) (hpos : 0 < p L) (hhalf : p 1 ≤ 1 / 2)
    (hp : AntitoneOn p (Set.Icc 0 L)) :
    ∃ (r : ℕ) (t : ℕ → ℕ), 1 ≤ r ∧ r ≤ L ∧ t 0 = 0 ∧
      StrictMonoOn t (Set.Icc 0 r) ∧ (∀ i ∈ Icc 1 r, t i ∈ Icc 1 L) ∧ Schedule r (p ∘ t) ∧
      ∀ (M : ℕ) (d : ℕ → ℕ),
        (∏ i ∈ Icc 1 r, (p (t i) / p (t (i-1))) ^ (M - d (t i))) ≤
          Real.exp (4 * M * (L : ℝ) ^ 2) * ∏ i ∈ Icc 1 L, (p i / p (i-1)) ^ (M - d i) := by
  obtain ⟨r, t, hr, hrL, ht0, hmono, ht, hgood, hkeep⟩ :=
    select_stages hL fun i => ((L : ℝ) + 1) ^ 4 ≤ p (i - 1) / p i
  have hpos' {i : ℕ} (hi : i ≤ L) : 0 < p i :=
    hpos.trans_le (hp ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, le_rfl⟩ hi)
  have htL (i : ℕ) (hi : i ∈ Icc 1 r) : t i ≤ L := (mem_Icc.mp (ht i hi)).2
  have hprev (i : ℕ) (hi : i ∈ Icc 1 r) :
      0 < p (t i - 1) ∧ p (t i - 1) ≤ p (t (i - 1)) := by
    obtain ⟨hi₁, hir⟩ := mem_Icc.mp hi
    have hle := (Nat.sub_le (t i) 1).trans (htL i hi)
    have hlt : t (i - 1) < t i := hmono ⟨Nat.zero_le _, (Nat.sub_le i 1).trans hir⟩
      ⟨Nat.zero_le _, hir⟩ (Nat.sub_lt hi₁ one_pos)
    have h := Nat.le_sub_one_of_lt hlt
    exact ⟨hpos' hle, hp ⟨Nat.zero_le _, h.trans hle⟩ ⟨Nat.zero_le _, hle⟩ h⟩
  refine ⟨r, t, hr, hrL, ht0, hmono, ht, ⟨by simp [ht0, hzero], fun i hi => hpos' (htL i hi),
    ?_, ?_⟩, ?_⟩
  · intro i hi
    have hi' := mem_Icc.mp (ht i hi)
    exact (hp ⟨Nat.zero_le _, hL⟩ ⟨Nat.zero_le _, hi'.2⟩ hi'.1).trans hhalf
  · intro h i hi
    refine le_trans (show ((r : ℝ) + 1) ^ 4 ≤ ((L : ℝ) + 1) ^ 4 by gcongr) ?_
    exact (hgood h i hi).trans (div_le_div_of_nonneg_right (hprev i hi).2 (hpos' (htL i hi)).le)
  intro M d
  calc
    _ ≤ ∏ i ∈ Icc 1 L, exp (4 * M * (L : ℝ)) * (p i / p (i - 1)) ^ (M - d i) := by
      refine prod_le_prod_of_injOn₀ t ?_ (image_subset_iff.mpr ht) ?_ ?_ ?_
      · rw [coe_Icc]
        exact (hmono.mono (Set.Icc_subset_Icc_left (Nat.zero_le _))).injOn
      · intro i hi
        obtain ⟨hy, hle⟩ := hprev i hi
        have hx := hpos' (htL i hi)
        exact (pow_le_pow_left₀ (div_nonneg hx.le (hy.le.trans hle))
          (div_le_div_of_nonneg_left hx.le hy hle) _).trans
            (le_mul_of_one_le_left (by positivity) (one_le_exp_iff.mpr (by positivity)))
      · intro i hi
        obtain ⟨hy, hle⟩ := hprev i hi
        exact pow_nonneg (div_nonneg (hpos' (htL i hi)).le (hy.le.trans hle)) _
      · intro i hi hnot
        have hiL := (mem_Icc.mp hi).2
        exact omitted_stage (hpos' hiL) (hpos' ((Nat.sub_le i 1).trans hiL))
          (le_of_not_ge fun h => hnot (hkeep i hi h))
    _ = _ := by
      rw [prod_mul_distrib, prod_const, Nat.card_Icc, Nat.add_sub_cancel, ← exp_mul_natCast,
        mul_assoc _ (L : ℝ), ← sq]

end Optimlib.AuxiliaryRows
