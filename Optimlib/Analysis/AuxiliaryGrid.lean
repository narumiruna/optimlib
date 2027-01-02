module

public import Optimlib.Analysis.TranslationGrid
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.AuxiliaryGrid

open Finset
open scoped BigOperators

def center {n m W L : ℕ} (u : SymmetricGrid n m (W + 2 * L)) : TranslationCount.Shift n m :=
  fun i => ((u i.1 i.2).val : ℤ) - L

/-- Tang and Lim, arXiv:2612.27844, Lemma 11, (94). -/
theorem compare_ratio {n m W L : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hW : 0 < W)
    (z : Ω → TranslationCount.Shift n m) (hz : ∀ a i, |z a i| ≤ (L : ℤ))
    (P : TranslationCount.Shift n m → Prop) [DecidablePred P] :
    (𝔼 x : SymmetricGrid n m W, if P (TranslationCount.gridPoint x) then (1 : ℝ) else 0) ≤
      (1 + 2 * (L : ℝ) / W) ^ (m * (n * (n + 1) / 2)) * (𝔼 a : Ω, 𝔼 u : SymmetricGrid n m (W + 2 * L),
        if P (center (W := W) (L := L) u + z a) then (1 : ℝ) else 0) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  rw [show 1 + 2 * (L : ℝ) / W = ((W + 2 * L : ℕ) : ℝ) / W by
    push_cast; rw [add_div, div_self hw.ne'], div_pow, mul_expect]
  refine le_expect univ_nonempty fun a _ => ?_
  let offset (i : Fin m × Sym2 (Fin n)) := ((L : ℤ) - z a i).toNat
  have hoff (i) : offset i ≤ 2 * L := by
    have := (abs_le.mp (hz a i)).1
    unfold offset
    omega
  let f (x : SymmetricGrid n m W) : SymmetricGrid n m (W + 2 * L) := fun i j =>
    ⟨(x i j).val + offset (i, j), Nat.add_lt_add_of_lt_of_le (x i j).isLt (hoff (i, j))⟩
  have hf (x) : center (W := W) (L := L) (f x) + z a = TranslationCount.gridPoint x := by
    ext ⟨i, j⟩
    have := (abs_le.mp (hz a (i, j))).2
    dsimp [center, f, offset, TranslationCount.gridPoint]
    omega
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_boole, sum_boole,
    SymmetricGrid.card, SymmetricGrid.card, Nat.cast_pow, Nat.cast_pow,
    div_mul_div_comm, mul_comm ((W : ℝ) ^ _),
    mul_div_mul_left _ _ (by positivity)]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card_of_injOn f ?_ ?_)) (by positivity)
  · intro x hx
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [hf]
    exact (mem_filter.mp hx).2
  · intro x _ y _ heq
    apply TranslationCount.gridPoint.injective
    rw [← hf x, ← hf y, heq]

theorem compare {n m W L : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (hW : 0 < W) (hsize : (W + 2 * L) ^ (m * (n * (n + 1) / 2)) ≤
      2 * W ^ (m * (n * (n + 1) / 2)))
    (z : Ω → TranslationCount.Shift n m) (hz : ∀ a i, |z a i| ≤ (L : ℤ))
    (P : TranslationCount.Shift n m → Prop) [DecidablePred P] :
    (𝔼 x : SymmetricGrid n m W, if P (TranslationCount.gridPoint x) then (1 : ℝ) else 0) ≤
      2 * (𝔼 a : Ω, 𝔼 u : SymmetricGrid n m (W + 2 * L),
        if P (center (W := W) (L := L) u + z a) then (1 : ℝ) else 0) := by
  have hw : (0 : ℝ) < W := by exact_mod_cast hW
  refine (compare_ratio hW z hz P).trans (mul_le_mul_of_nonneg_right ?_
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => by split <;> norm_num))
  rw [show 1 + 2 * (L : ℝ) / W = ((W + 2 * L : ℕ) : ℝ) / W by
    push_cast; rw [add_div, div_self hw.ne'], div_pow, div_le_iff₀ (by positivity)]
  exact_mod_cast hsize

end Optimlib.AuxiliaryGrid
