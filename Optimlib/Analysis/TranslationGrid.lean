module

public import Optimlib.Analysis.DiagonalShift
public import Optimlib.Analysis.TranslationCount
import Optimlib.Analysis.TranslationBox
import Optimlib.Analysis.TranslationWidth
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset Real
open scoped BigOperators

variable {n m W : ℕ} {σ : Type*} {K : ℝ}

abbrev Shift (n m : ℕ) := Fin m × Sym2 (Fin n) → ℤ

def gridPoint : SymmetricGrid n m W ↪ Shift n m where
  toFun x i := (x i.1 i.2).val
  inj' := by
    intro x y h
    funext i j
    exact Fin.ext (Int.ofNat_injective (congrFun h (i, j)))

/-- Tang and Lim, arXiv:2612.27844, Lemma 5, Case 1, (43). -/
theorem grid_le {P : System (SymmetricGrid n m W) (Shift n m) σ} {a : σ}
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hK : 0 < K) (hstop : K ≤ 0.18 * m)
    (hpoint : P.point = gridPoint) (hsize : ∀ z i, |(z i : ℝ)| ≤ P.size z)
    (ha : P.valid a 0) (event : SymmetricGrid n m W → Prop) [DecidablePred event]
    (hs : Steps P {x | event x} W K) :
    (𝔼 x, if event x then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-K / 2) := by
  have hd' : n * (n + 1) / 2 ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith only [hn])
  have hm := hd.le.trans hd'
  have hdim : m * (n * (n + 1) / 2) ≤ n ^ 4 := by
    rw [show 4 = 2 + 2 from rfl, pow_add]
    exact Nat.mul_le_mul hm hd'
  obtain ⟨hW, hdepth, hbox⟩ := width_bounds hn hm hdim hw
  have hW₀ := zero_lt_one.trans hW
  obtain ⟨V, hv, hsub⟩ := hs.exists_translates hW hK ha hstop hdepth
  have hupper := card_le_box (W := W) (r := (W : ℝ) ^ (0.98 : ℝ)) (by positivity) V
  have hcard : Fintype.card (Fin m × Sym2 (Fin n)) = m * (n * (n + 1) / 2) := by
    rw [Fintype.card_prod, Fintype.card_fin, Sym2.card, Fintype.card_fin,
      Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n]
  rw [hcard] at hupper
  have htrans := hv.trans ((hupper (by
    intro z hz i
    obtain ⟨x, _, u, _, hu, rfl⟩ := hsub z hz
    obtain ⟨hl, hr⟩ := abs_le.mp ((hsize u i).trans hu)
    rw [hpoint, Pi.add_apply, Int.cast_add]
    change _ ≤ ((((x i.1 i.2).val : ℤ) : ℝ)) + _ ∧ _
    have hlt : (((x i.1 i.2).val : ℤ) : ℝ) + 1 ≤ W := by exact_mod_cast (x i.1 i.2).isLt
    exact ⟨hl.trans (le_add_of_nonneg_left (by positivity)),
      add_le_add (le_sub_iff_add_le.mpr hlt) hr⟩)).trans hbox)
  rw [mul_assoc, mul_le_mul_iff_right₀ zero_lt_two] at htrans
  rw [Fintype.expect_eq_sum_div_card, sum_boole, SymmetricGrid.card, Nat.cast_pow, neg_div,
    rpow_neg hW₀.le, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity),
    mul_comm]
  exact htrans

end Optimlib.TranslationCount
