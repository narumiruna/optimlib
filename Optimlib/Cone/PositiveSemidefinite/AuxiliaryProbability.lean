module

public import Optimlib.Analysis.AuxiliaryGrid
public import Optimlib.Analysis.AuxiliaryWidths
public import Optimlib.Cone.PositiveSemidefinite.AuxiliaryShift
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryGrid

open Finset TranslationCount
open scoped BigOperators

variable {m n W r : ℕ}

local notation "J" => Sym2 (Fin n)
local notation "S" => SymmetricMatrix (Fin n)

theorem IsComplement.shift_le {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)}
    {b : Fin r → ι → ℤ} (h : IsComplement W E b)
    (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ W) (hd : Fintype.card ι ≤ n ^ 2)
    (p : Fin r → Fin (second W)) (j : ι) :
    |∑ k, b k j * ((p k).val : ℤ)| ≤ (radius W : ℤ) := by
  have hr : (r : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast h.size.le.trans ((Nat.sub_le _ _).trans hd)
  suffices |∑ k, (b k j : ℝ) * ((p k).val : ℝ)| ≤ (radius W : ℝ) by exact_mod_cast this
  calc
    _ ≤ ∑ k, |(b k j : ℝ) * ((p k).val : ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin r, (W : ℝ) ^ (0.08 : ℝ) * second W := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg (p k).val : (0 : ℝ) ≤ (p k).val)]
      exact mul_le_mul (h.entry k j) (Nat.cast_le.mpr (p k).isLt.le) (by positivity) (by positivity)
    _ ≤ (n : ℝ) ^ 2 * ((W : ℝ) ^ (0.08 : ℝ) * second W) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hr (by positivity)
    _ ≤ _ := (widths hn hw).2.2.2.2.2.2.1

noncomputable def first (W : ℕ) := W + 2 * radius W

noncomputable def baseDraw (W : ℕ) (u : SymmetricGrid n m (first W)) : Shift n m :=
  center (W := W) (L := radius W) u

theorem compare_rows {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (a : Fin m → S) (z : Ω → Shift n m) (hz : ∀ p i, |z p i| ≤ (radius W : ℤ))
    (P : (Fin m → S) → Prop) [DecidablePred P] :
    (𝔼 u : SymmetricGrid n m W, if P (SymmetricGrid.perturb a u) then (1 : ℝ) else 0) ≤
      2 * (𝔼 p : Ω, 𝔼 u : SymmetricGrid n m (first W),
        if P (rows a (baseDraw W u + z p)) then (1 : ℝ) else 0) := by
  have hdim : m * (n * (n + 1) / 2) ≤ n ^ 4 := by
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul hm (Nat.div_le_of_le_mul (by nlinarith only [hn]))
  have hs := widths hn hw
  refine le_trans (le_of_eq ?_) (compare hs.1 (hs.2.2.2.2.2.2.2 _ hdim) z hz (fun v => P (rows a v)))
  refine expect_congr rfl fun i _ => ?_
  rw [rows_gridPoint]

/-- Tang and Lim, arXiv:2612.27844, Lemma 11, (92)–(94), Case 2. -/
theorem IsComplement.compare_vector {E : Submodule ℝ (Fin m → ℝ)} {b : Fin r → Fin m → ℤ}
    (h : IsComplement W E b) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (a : Fin m → S) (P : (Fin m → S) → Prop) [DecidablePred P] :
    (𝔼 u : SymmetricGrid n m W, if P (SymmetricGrid.perturb a u) then (1 : ℝ) else 0) ≤
      2 * (𝔼 p : SymmetricGrid n r (second W), 𝔼 u : SymmetricGrid n m (first W),
        if P (rows a (baseDraw W u + vectorShift b p)) then (1 : ℝ) else 0) := by
  have : NeZero (second W) := ⟨(widths hn hw).2.1.ne'⟩
  exact compare_rows hn hm hw a (vectorShift b) (fun p i =>
    h.shift_le hn hw (by simpa using hm) (fun k => p k i.2) i.1) P

/-- Tang and Lim, arXiv:2612.27844, Lemma 11, (92)–(94), Case 3. -/
theorem IsComplement.compare_matrix {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (h : IsComplement W E b) (hn : 2 ≤ n) (hm : m ≤ n ^ 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (a : Fin m → S) (P : (Fin m → S) → Prop) [DecidablePred P] :
    (𝔼 u : SymmetricGrid n m W, if P (SymmetricGrid.perturb a u) then (1 : ℝ) else 0) ≤
      2 * (𝔼 p : Fin m → Fin r → Fin (second W), 𝔼 u : SymmetricGrid n m (first W),
        if P (rows a (baseDraw W u + matrixShift b p)) then (1 : ℝ) else 0) := by
  have : NeZero (second W) := ⟨(widths hn hw).2.1.ne'⟩
  have hd : Fintype.card J ≤ n ^ 2 := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_le_of_le_mul (by nlinarith only [hn])
  exact compare_rows hn hm hw a (matrixShift b) (fun p i => h.shift_le hn hw hd (p i.1) i.2) P

end Optimlib.AuxiliaryGrid
