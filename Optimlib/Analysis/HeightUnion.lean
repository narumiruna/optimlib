module

public import Optimlib.Analysis.FiniteCover
public import Optimlib.Analysis.FiniteHeight
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Finset Module
open scoped Classical BigOperators

namespace Optimlib.RationalSubspace

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι] {n m s k W : ℕ} {D H : ℝ}

def bounded (ι : Type*) [Fintype ι] (s : ℕ) (D : ℝ) : Set (Submodule ℝ (ι → ℝ)) :=
  {E | finrank ℝ E = s ∧ IsRational E ∧ height E ≤ D}

theorem finite_bounded (ι : Type*) [Fintype ι] (s : ℕ) (D : ℝ) :
    (bounded ι s D).Finite :=
  (finite_height_le D).subset fun _ h => h.2

theorem expect_bounded_le (event : Submodule ℝ (ι → ℝ) → Ω → Prop) {p : ℝ}
    (h : ∀ E ∈ bounded ι s D, (𝔼 u, if event E u then (1 : ℝ) else 0) ≤ p) :
    (𝔼 u, if ∃ E ∈ bounded ι s D, event E u then (1 : ℝ) else 0) ≤
      (bounded ι s D).ncard * p := by
  let : Fintype (bounded ι s D) := (finite_bounded ι s D).fintype
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine expect_le_of_finite_cover _ (fun E : bounded ι s D => event E.val)
    ?_ (fun E => h E E.property)
  rintro u ⟨E, hE, he⟩
  exact ⟨⟨E, hE⟩, he⟩

theorem expect_bounded_le_of_count (event : Submodule ℝ (ι → ℝ) → Ω → Prop)
    (hn : 2 ≤ n) (hp : Fintype.card ι ≤ n ^ 2) (hs : s ≤ m) (hH : 0 ≤ H)
    (hcount : ((bounded ι s D).ncard : ℝ) ≤ H * (Fintype.card ι).choose s)
    (h : ∀ E ∈ bounded ι s D, (𝔼 u, if event E u then (1 : ℝ) else 0) ≤
        (n : ℝ) ^ (k * m) / (W : ℝ) ^ (m - s)) :
    (𝔼 u, if ∃ E ∈ bounded ι s D, event E u then (1 : ℝ) else 0) ≤
      H * (n : ℝ) ^ ((2 + k) * m) / (W : ℝ) ^ (m - s) := by
  have hC : (Fintype.card ι).choose s ≤ n ^ (2 * m) := by
    rw [pow_mul]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hp s).trans
      (Nat.pow_le_pow_right (pow_pos (by omega) _) hs))
  refine (expect_bounded_le event h).trans ?_
  rw [add_mul, pow_add, ← mul_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right
    (hcount.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC) hH)) (by positivity)

theorem expect_small_height_le (event : Submodule ℝ (ι → ℝ) → Ω → Prop)
    (hn : 2 ≤ n) (hp : Fintype.card ι ≤ n ^ 2) (hs : s ≤ m)
    (hD : 1 ≤ D) (hD' : D < Real.sqrt 2)
    (h : ∀ E ∈ bounded ι s D, (𝔼 u, if event E u then (1 : ℝ) else 0) ≤
        (n : ℝ) ^ (k * m) / (W : ℝ) ^ (m - s)) :
    (𝔼 u, if ∃ E ∈ bounded ι s D, event E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ ((2 + k) * m) / (W : ℝ) ^ (m - s) := by
  have hc : ((bounded ι s D).ncard : ℝ) ≤ 1 * (Fintype.card ι).choose s := by
    rw [Set.ncard_def, bounded, encard_height_eq_choose s hD hD', ENat.toNat_natCast, one_mul]
  simpa only [one_mul] using expect_bounded_le_of_count event hn hp hs zero_le_one hc h

end Optimlib.RationalSubspace
