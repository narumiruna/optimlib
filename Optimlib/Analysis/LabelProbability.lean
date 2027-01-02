module

public import Optimlib.Analysis.AlphabetSavings
public import Optimlib.Analysis.LabelAlphabet
public import Optimlib.Analysis.LabelInterval
public import Optimlib.Analysis.LabelMinor
public import Mathlib.Algebra.Order.BigOperators.Expect

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Finset Real Module PairedSavings PenalizedMinimizer
open scoped BigOperators

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {E : Submodule ℝ (ι → ℝ)}
  {W δ : ℝ} {b : Basis κ ℤ (integerLattice E)} {P : κ → ι} {θ : κ → ℝ}

theorem logb_labels_le [DecidableEq κ] (hE : IsRational E) (he : 0 < finrank ℝ E)
    (b : Basis κ ℤ (integerLattice E)) (hW : 1 < W) (hw : 3 ≤ W ^ (0.001 : ℝ))
    (P : κ → ι) (hp : (Matrix.of fun i j => (b i).val (P j)).det ≠ 0) :
    logb W {q | IsLabel b P q}.ncard ≤ cost W E - 0.029 * finrank ℝ E := by
  have her : finrank ℝ E = Fintype.card κ :=
    hE.finrank_integerLattice.symm.trans (finrank_eq_card_basis b)
  have := Fintype.card_pos_iff.mp (her ▸ he : 0 < Fintype.card κ)
  have h₃ := three_le_ncard_labels b P hp
  have hD := zero_lt_one.trans_le (one_le_height E)
  have hq := logb_le_logb_of_le hW (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h₃))
    (ncard_labels_le b P hp)
  rw [logb_mul (by positivity) hD.ne', logb_pow] at hq
  have hh := (logb_le_iff_le_rpow hW (by norm_num : (0 : ℝ) < 3)).mpr hw
  rw [cost, her]
  linarith only [hq, mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card κ))]

theorem exists_alphabet [DecidableEq κ] (hE : IsRational E) (he : 0 < finrank ℝ E)
    (b : Basis κ ℤ (integerLattice E)) (hW : 1 < W) (hw : 3 ≤ W ^ (0.001 : ℝ)) :
    ∃ (P : κ → ι) (Q : Finset (κ → ℤ)),
      (Matrix.of fun i j => (b i).val (P j)).det ≠ 0 ∧ (∀ q, q ∈ Q ↔ IsLabel b P q) ∧
      (∀ k : ι, (fun i => (b i).val k) ∈ Q) ∧ 3 ≤ Q.card ∧
      logb W Q.card ≤ cost W E - 0.029 * finrank ℝ E := by
  have her : finrank ℝ E = Fintype.card κ :=
    hE.finrank_integerLattice.symm.trans (finrank_eq_card_basis b)
  have := Fintype.card_pos_iff.mp (her ▸ he : 0 < Fintype.card κ)
  obtain ⟨P, hp, hall⟩ := exists_label_minor b
  let Q := (finite_labels b P hp).toFinset
  have hQ (q) : q ∈ Q ↔ IsLabel b P q := Set.Finite.mem_toFinset _
  have hcard : Q.card = {q | IsLabel b P q}.ncard := (Set.ncard_eq_toFinset_card _ _).symm
  have h₃ := three_le_ncard_labels b P hp
  refine ⟨P, Q, hp, hQ, fun k => (hQ _).mpr (hall k), h₃.trans hcard.ge, ?_⟩
  rw [hcard]
  exact logb_labels_le hE he b hW hw P hp

theorem LabelBound.expect_le {i L : ℕ} {f : ℕ → ℝ} (h : LabelBound b P θ W δ (f i))
    (hW : 1 < W) (hL : f L = 1) (Q : Finset (κ → ℤ)) (hQ : Q.Nonempty)
    (hq : ∀ q ∈ Q, IsLabel b P q) (c : ℝ) :
    (𝔼 q ∈ Q, if |(∑ j, θ j * (q j : ℝ)) - c| ≤ δ then (1 : ℝ) else 0) ≤
      W ^ (-alphabet L (cost W E) (logb W Q.card) f i) := by
  let test (q : κ → ℤ) := |(∑ j, θ j * (q j : ℝ)) - c| ≤ δ
  let s := Q.filter test
  obtain ⟨hc, hlast⟩ := h s c (fun q h => hq q (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have hcard : 0 < (Q.card : ℝ) := Nat.cast_pos.mpr hQ.card_pos
  have h₀ := zero_lt_one.trans hW
  have hone : (s.card : ℝ) / Q.card ≤ 1 :=
    (div_le_one hcard).mpr (Nat.cast_le.mpr (card_filter_le Q test))
  rw [expect_eq_sum_div_card, sum_boole]
  change (s.card : ℝ) / Q.card ≤ _
  rw [alphabet]
  split
  · simpa using hone
  split
  · rename_i hi
    rw [rpow_neg h₀.le, rpow_logb h₀ hW.ne' hcard, ← one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlast (hi ▸ hL)) hcard.le
  dsimp only
  split
  · rw [div_le_iff₀ hcard]
    calc
      _ ≤ _ := hc
      _ = _ := by
        rw [show cost W E * (1 - f i) + 0.001 =
          -(logb W Q.card - cost W E * (1 - f i) - 0.001) + logb W Q.card by ring,
          rpow_add h₀, rpow_logb h₀ hW.ne' hcard]
  · simpa using hone

end Optimlib.RationalSubspace
