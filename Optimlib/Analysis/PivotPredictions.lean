module

public import Optimlib.Analysis.DiagonalShift
public import Optimlib.Analysis.PivotRecords
public import Optimlib.Analysis.PredictionCover
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.PivotRecords

variable {n m s W C : ℕ}

abbrev Active (n m : ℕ) := {t : Record n m //
  (t.2.2.2.val.card = rank m ∧ t.2.2.1 = none) ∨
  (t.2.2.2.val.card < rank m ∧ ∃ a ∈ t.2.2.2.val, t.2.2.1 = some a)}

def trailing (t : Active n m) : Finset (Fin n) := t.val.2.2.2.val

def entries (t : Active n m) : Finset (Fin m × Sym2 (Fin n)) :=
  let block := ({t.val.1} : Finset (Fin m)) ×ˢ (trailing t).sym2
  match t.val.2.2.1 with
  | none => block
  | some a => block ∪ (univ.erase t.val.1) ×ˢ {s(a, a)}

theorem card_entries (t : Active n m) :
    (entries t).card = columns m (trailing t).card := by
  let block := ({t.val.1} : Finset (Fin m)) ×ˢ (trailing t).sym2
  have hb : block.card = size (trailing t).card := by
    rw [card_product, card_singleton, one_mul, card_sym2, Nat.choose_two_right,
      Nat.add_sub_cancel, mul_comm, size]
  have hm := t.val.1.isLt
  rcases t.property with ⟨hj, ht⟩ | ⟨hj, a, _, ht⟩
  · change (trailing t).card = rank m at hj
    rw [entries, ht, columns, ite_eq_left hj]
    exact hb
  · change (trailing t).card < rank m at hj
    have hd : Disjoint block ((univ.erase t.val.1) ×ˢ {s(a, a)}) := by
      refine disjoint_left.mpr fun p hp hq => ?_
      exact (mem_erase.mp (mem_product.mp hq).1).1
        (mem_singleton.mp (mem_product.mp hp).1)
    rw [entries, ht, columns, ite_eq_right hj.ne]
    change (block ∪ _).card = _
    rw [card_union_of_disjoint hd, hb, card_product, card_singleton, mul_one,
      card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    omega

theorem entries_trailing (t : Active n m) {i : Fin m} {p : Sym2 (Fin n)}
    (hp : (i, p) ∈ entries t) : p ∈ (trailing t).sym2 := by
  rcases t.property with ⟨_, ht⟩ | ⟨_, a, ha, ht⟩
  · rw [entries, ht] at hp
    exact (mem_product.mp hp).2
  · rw [entries, ht] at hp
    rcases mem_union.mp hp with hb | h
    · exact (mem_product.mp hb).2
    · rw [show p = s(a, a) from mem_singleton.mp (mem_product.mp h).2]
      exact Finset.mk_mem_sym2_iff.mpr ⟨ha, ha⟩

theorem expect_le_of_predictions [NeZero W] (hn : 2 ≤ n) (hs : 1 ≤ s)
    (hsm : s < m) (hmn : m < size n) (hC : 3 ≤ C)
    (bad : SymmetricGrid n m W → Prop) [DecidablePred bad]
    (event : Active n m → SymmetricGrid n m W → Prop)
    (hcover : ∀ u, bad u → ∃ t, event t u)
    (hfit : ∀ t, PolynomialCount.HasPredictions (fun u => Function.uncurry u)
      (entries t) (params m s (trailing t).card) (C * n) (event t)) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((8 + (4 * C ^ 2 + 6) * C) * m) / (W : ℝ) ^ (m - s) := by
  have hm : m ≤ n ^ 2 := by
    have h : n * (n + 1) ≤ 2 * n ^ 2 := by
      calc
        _ ≤ n * (2 * n) := Nat.mul_le_mul_left n (by omega)
        _ = _ := by ring
    unfold size at hmn
    omega
  have hcount (t : Active n m) := counts hs hsm
    (show (trailing t).card ≤ rank m from t.val.2.2.2.property)
  refine PolynomialCount.expect_le_of_prediction_cover (Equiv.curry _ _ _).symm bad event
    entries (fun t => params m s (trailing t).card) hcover hfit hn hm ?_ ?_ le_rfl ?_
  · intro t
    rw [card_entries]
    exact (hcount t).1.trans (Nat.mul_le_mul_right m hC)
  · intro t
    rw [card_entries]
    exact (hcount t).2
  · exact (Fintype.card_subtype_le _).trans (card_le hn (hs.trans hsm.le) hmn)

end Optimlib.PivotRecords
