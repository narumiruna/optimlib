module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.NormNum

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset

/-- Tang and Lim (2026), arXiv:2612.27844, §4.1, between (28) and (29). -/
def Interior (r k H x : ℝ) : Prop := ∀ z : ℤ, k / H ≤ |x - (r + (z : ℝ) * k)|

private theorem eq_of_not_interior {k H x : ℝ} {n a b : ℕ}
    (hk : 0 < k) (hH : 2 * (n : ℝ) < H) (ha : a < n) (hb : b < n)
    (ha' : ¬ Interior (a * (k / n)) k H x) (hb' : ¬ Interior (b * (k / n)) k H x) :
    a = b := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt ha)
  have hstep := div_pos hk hn
  have hgap : k / H + k / H < k / n := by
    rw [← add_div, div_lt_div_iff₀ ((mul_pos zero_lt_two hn).trans hH) hn,
      ← two_mul, mul_comm 2, mul_assoc]
    exact mul_lt_mul_of_pos_left hH hk
  have near (j : ℕ) (hj : ¬ Interior (j * (k / n)) k H x) :
      ∃ z : ℤ, |x - ((j : ℤ) + z * n : ℤ) * (k / n)| < k / H := by
    obtain ⟨z, hz⟩ := not_forall.mp hj
    refine ⟨z, ?_⟩
    rw [Int.cast_add, Int.cast_natCast, Int.cast_mul, Int.cast_natCast, add_mul,
      mul_assoc, mul_div_cancel₀ _ hn.ne']
    exact lt_of_not_ge hz
  obtain ⟨u, hu⟩ := near a ha'
  obtain ⟨v, hv⟩ := near b hb'
  have h := ((abs_sub_le _ x _).trans_lt
    (add_lt_add ((abs_sub_comm _ _).trans_lt hu) hv)).trans hgap
  rw [← sub_mul, abs_mul, abs_of_pos hstep, mul_lt_iff_lt_one_left hstep,
    ← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff,
    sub_eq_zero] at h
  simpa only [Int.add_mul_emod_self_right, ← Int.natCast_emod, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Int.natCast_inj] using congrArg (· % (n : ℤ)) h

/-- Tang and Lim (2026), arXiv:2612.27844, §4.1, equations (28)–(29). -/
theorem exists_interiors {Ω ι : Type*} [Fintype ι] {k H : ℝ} {d : ℕ}
    (hd : 1 ≤ d) (hi : Fintype.card ι ≤ d) (hk : 0 < k) (hH : 4 * (d : ℝ) < H)
    (s : Finset Ω) (x : Ω → ι → ℝ) :
    ∃ (r : ℝ) (t : Finset Ω), t ⊆ s ∧ s.card ≤ 2 * t.card ∧
      ∀ u ∈ t, ∀ i, Interior r k H (x u i) := by
  classical
  let r (j : ℕ) := j * (k / (2 * d : ℕ))
  let good (j : ℕ) (u : Ω) := ∀ i, Interior (r j) k H (x u i)
  have hH' : 2 * ((2 * d : ℕ) : ℝ) < H := by
    norm_num [← mul_assoc]
    exact hH
  have hbad (u : Ω) : #{j ∈ range (2 * d) | ¬ good j u} ≤ d := by
    refine le_trans ?_ hi
    rw [← card_univ]
    refine card_le_card_of_forall_subsingleton (fun j i => ¬ Interior (r j) k H (x u i)) ?_ ?_
    · intro j hj
      obtain ⟨i, h⟩ := not_forall.mp (mem_filter.mp hj).2
      exact ⟨i, mem_univ _, h⟩
    · intro i _ a ha b hb
      exact eq_of_not_interior hk hH' (mem_range.mp (mem_filter.mp ha.1).1)
        (mem_range.mp (mem_filter.mp hb.1).1) ha.2 hb.2
  have hsum : ∑ j ∈ range (2 * d), 2 * #{u ∈ s | ¬ good j u} ≤
      ∑ _j ∈ range (2 * d), s.card := by
    rw [← mul_sum, sum_const, card_range, smul_eq_mul, mul_assoc, mul_comm d]
    simp_rw [card_filter] at hbad ⊢
    rw [sum_comm]
    exact Nat.mul_le_mul_left 2 (s.sum_le_card_nsmul _ d fun u _ => hbad u)
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le (nonempty_range_iff.mpr (by omega)) hsum
  refine ⟨r j, s.filter (good j), filter_subset _ _, ?_, fun u hu => (mem_filter.mp hu).2⟩
  have := card_filter_add_card_filter_not (s := s) (good j)
  omega

end Optimlib.TranslationCount
