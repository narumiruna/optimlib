module

public import Optimlib.Analysis.SchurStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ

inductive Greedy (Z : M) (τ : ℝ) : Finset ι → M → Prop
  | start : Greedy Z τ univ 0
  | step {J : Finset ι} {K : Matrix ι ι ℝ} {p : ι}
      (prev : Greedy Z τ J K) (hp : p ∈ J)
      (hmax : ∀ i ∈ J, residual Z K i i ≤ residual Z K p p)
      (hbig : τ < residual Z K p p) :
      Greedy Z τ (J.erase p) (update Z K p)

variable {Z K : Matrix ι ι ℝ} {J : Finset ι} {τ : ℝ}

namespace Greedy

theorem partialInverse (h : Greedy Z τ J K) (hz : Z.PosDef) : IsPartialInverse Z J K := by
  induction h with
  | start => exact initial Z
  | step _ hp _ _ ih => exact ih.step hz hp

theorem mono (h : Greedy Z τ J K) {c : ℝ} (hc : c ≤ τ) : Greedy Z c J K := by
  induction h with
  | start => exact .start
  | step _ hp hm hb ih => exact ih.step hp hm (hc.trans_lt hb)

private theorem card_step {p : ι} (hp : p ∈ J) :
    Fintype.card ι - (J.erase p).card = Fintype.card ι - J.card + 1 := by
  have := card_pos.mpr (show J.Nonempty from ⟨p, hp⟩)
  have := card_le_univ J
  rw [card_erase_of_mem hp]
  omega

theorem graph_le (h : Greedy Z τ J K) (hz : Z.PosDef) (i j : ι) :
    |graph Z K i j| ≤ (2 : ℝ) ^ (Fintype.card ι - J.card) := by
  induction h generalizing j with
  | start =>
    simp only [graph, Matrix.zero_mul, sub_zero, card_univ, Nat.sub_self,
      pow_zero, Matrix.one_apply]
    split <;> simp
  | @step J K p prev hp hm _ ih =>
    have hK := prev.partialInverse hz
    rw [graph_update hz.isHermitian.isSymm hK.symm, card_step hp, pow_succ, mul_two]
    refine (abs_sub _ _).trans (add_le_add (ih j) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hK.multiplier_le hz hp hm j)).trans (ih p)

theorem inverse_le (h : Greedy Z τ J K) (hz : Z.PosDef) (ht : 0 < τ) (i j : ι) :
    |K i j| ≤ τ⁻¹ * 4 ^ (Fintype.card ι - J.card) := by
  induction h with
  | start => simp [ht.le]
  | @step J K p prev hp _ hb ih =>
    have hh := prev.graph_le hz
    have hpos := ht.trans hb
    rw [update, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      col_apply, col_apply, card_step hp]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_inv, abs_of_pos hpos, abs_mul]
    have hmul := mul_le_mul (hh i p) (hh j p) (abs_nonneg _) (by positivity)
    rw [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] at hmul
    have hstep := mul_le_mul (inv_anti₀ ht hb.le) hmul (by positivity) (by positivity)
    rw [pow_succ]
    nlinarith only [ih, hstep, abs_nonneg (K i j)]

end Greedy

private theorem shrink (hz : Z.PosDef) (r : ℕ) (hr : r ≤ J.card)
    (h : Greedy Z 0 J K) (hb : ∀ i ∈ J, residual Z K i i ≤ τ) :
    ∃ (L : Finset ι) (A : M), L.card = r ∧ Greedy Z 0 L A ∧ ∀ i ∈ L, residual Z A i i ≤ τ := by
  induction J using Finset.strongInductionOn generalizing K with
  | _ J ih =>
    rcases hr.eq_or_lt with he | hl
    · exact ⟨J, K, he.symm, h, hb⟩
    obtain ⟨p, hp, hmax⟩ := J.exists_max_image (fun i => residual Z K i i)
      (card_pos.mp ((Nat.zero_le _).trans_lt hl))
    have hK := h.partialInverse hz
    refine ih _ (erase_ssubset hp) (by rw [card_erase_of_mem hp]; omega)
      (h.step hp hmax (hK.residual_pos hz hp)) ?_
    exact fun i hi => (hK.residual_diag_le hz hp i).trans (hb i (mem_of_mem_erase hi))

structure Selected (Z : M) (r : ℕ) (τ : ℝ) (J : Finset ι) (K : M) : Prop where
  card_le : J.card ≤ r
  greedy : Greedy Z 0 J K
  large : J.card < r → Greedy Z τ J K
  small : ∀ i j, |residual Z K i j| ≤ τ

private theorem stop (hz : Z.PosDef) (r : ℕ) (ht : 0 < τ)
    (h : Greedy Z τ J K) (hb : ∀ i ∈ J, residual Z K i i ≤ τ) :
    ∃ (L : Finset ι) (A : M), Selected Z r τ L A := by
  by_cases hj : J.card ≤ r
  · exact ⟨J, K, hj, h.mono ht.le, fun _ => h,
      (h.partialInverse hz).residual_abs_le hz ht.le hb⟩
  obtain ⟨L, A, hc, hg, hsmall⟩ := shrink hz r (le_of_not_ge hj) (h.mono ht.le) hb
  exact ⟨L, A, hc.le, hg, fun hl => (hl.ne hc).elim,
    (hg.partialInverse hz).residual_abs_le hz ht.le hsmall⟩

theorem exists_selected (hz : Z.PosDef) (r : ℕ) (ht : 0 < τ) :
    ∃ (J : Finset ι) (K : M), Selected Z r τ J K := by
  suffices ∀ (J : Finset ι) (K : M), Greedy Z τ J K →
      ∃ (L : Finset ι) (A : M), Selected Z r τ L A from this univ 0 .start
  intro J
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    intro K hg
    rcases J.eq_empty_or_nonempty with hJ | hJ
    · exact stop hz r ht hg (by simp [hJ])
    obtain ⟨p, hp, hmax⟩ := J.exists_max_image (fun i => residual Z K i i) hJ
    rcases le_or_gt (residual Z K p p) τ with hb | hb
    · exact stop hz r ht hg fun i hi => (hmax i hi).trans hb
    · exact ih _ (erase_ssubset hp) _ (hg.step hp hmax hb)

end Optimlib.SchurPivot
