module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Card

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib

abbrev SymmetricGrid (n m W : ℕ) := Fin m → Sym2 (Fin n) → Fin W

namespace SymmetricGrid

abbrev BitIndex (n m ℓ : ℕ) := Fin m × Sym2 (Fin n) × Fin ℓ

def bitEquiv (n m ℓ : ℕ) : SymmetricGrid n m (2 ^ ℓ) ≃ (BitIndex n m ℓ → Bool) :=
  let bits : Fin (2 ^ ℓ) ≃ (Fin ℓ → Bool) :=
    finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)
  let row := (Equiv.arrowCongr (Equiv.refl (Sym2 (Fin n))) bits).trans (Equiv.curry _ _ _).symm
  (Equiv.arrowCongr (Equiv.refl (Fin m)) row).trans (Equiv.curry _ _ _).symm

theorem card_bitIndex (n m ℓ : ℕ) :
    Fintype.card (BitIndex n m ℓ) = m * (n * (n + 1) / 2) * ℓ := by
  simp only [BitIndex, Fintype.card_prod, Sym2.card, Fintype.card_fin, Nat.choose_two_right,
    Nat.add_sub_cancel, mul_assoc, mul_comm (n + 1) n]

theorem card (n m W : ℕ) :
    Fintype.card (SymmetricGrid n m W) = W ^ (m * (n * (n + 1) / 2)) := by
  simp only [SymmetricGrid, Fintype.card_fun, Fintype.card_fin, Sym2.card,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1) n, ← pow_mul, mul_comm _ m]

end SymmetricGrid

def SymmetricGrid.DiagonalShift {n m W : ℕ} (u v : SymmetricGrid n m W) (i : Fin m) (t : ℤ) : Prop :=
  ∀ (j : Fin m) (a b : Fin n), ((v j s(a, b)).val : ℤ) = ((u j s(a, b)).val : ℤ) +
    if j = i ∧ a = b then t else 0

variable {n m W : ℕ}

private def encodeDiagonal (u : SymmetricGrid n m W) (i : Fin m) (a : Fin n) (x : Fin W) :
    SymmetricGrid n m W := fun j p =>
  if j = i ∧ p.IsDiag then
    if p = s(a, a) then x else
      ⟨(u j p).val - (u i s(a, a)).val, lt_of_le_of_lt (Nat.sub_le _ _) (u j p).isLt⟩
  else u j p

private theorem shift_of_encodeDiagonal_eq {u v : SymmetricGrid n m W} {i : Fin m}
    {a : Fin n} {x y : Fin W}
    (hu : ∀ b, (u i s(a, a)).val ≤ (u i s(b, b)).val)
    (hv : ∀ b, (v i s(a, a)).val ≤ (v i s(b, b)).val)
    (he : encodeDiagonal u i a x = encodeDiagonal v i a y) :
    SymmetricGrid.DiagonalShift u v i ((v i s(a, a)).val - (u i s(a, a)).val : ℤ) := by
  intro j b c
  have e := congrArg Fin.val (congrFun₂ he j s(b, c))
  by_cases hj : j = i ∧ b = c
  · rw [ite_eq_left hj]
    obtain ⟨rfl, rfl⟩ := hj
    by_cases hb : b = a
    · subst b
      simp
    simp [encodeDiagonal, hb] at e
    specialize hu b
    specialize hv b
    omega
  · simp [encodeDiagonal, hj] at e
    simp [hj, e]

private theorem eq_of_diagonalShift_zero {u v : SymmetricGrid n m W} {i : Fin m} {t : ℤ}
    (h : SymmetricGrid.DiagonalShift u v i t) (ht : t = 0) : u = v := by
  funext j p
  refine p.ind fun a b => Fin.ext ?_
  simpa [ht] using (h j a b).symm

theorem SymmetricGrid.expect_le_of_diagonalShift {n m W : ℕ} [NeZero n] [NeZero W]
    (bad : SymmetricGrid n m W → Prop) [DecidablePred bad]
    (h : ∀ u, bad u → ∃ i : Fin m, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ v t, SymmetricGrid.DiagonalShift u v i t → 1 ≤ σ * (t : ℝ) → ¬ bad v) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (2 * (m : ℝ) * n) / W := by
  have witness (u : Subtype bad) :
      ∃ (i : Fin m) (pos : Bool), ∀ (v : Subtype bad) (t : ℤ),
        SymmetricGrid.DiagonalShift u.val v.val i t → (if pos then t else -t) < 1 := by
    obtain ⟨i, σ, hs, hex⟩ := h u u.2
    refine ⟨i, decide (σ = 1), fun v t hshift => ?_⟩
    have ht : σ * (t : ℝ) < 1 := lt_of_not_ge fun ht => hex v t hshift ht v.2
    simp only [decide_eq_true_eq]
    split <;> rename_i hσ
    · rw [hσ, one_mul] at ht
      exact_mod_cast ht
    · rw [hs.resolve_left hσ, neg_one_mul] at ht
      exact_mod_cast ht
  choose i pos hpos using witness
  have minimum (u : Subtype bad) :
      ∃ a : Fin n, ∀ b, (u.val (i u) s(a, a)).val ≤ (u.val (i u) s(b, b)).val := by
    simpa using exists_min_image univ (fun a => (u.val (i u) s(a, a)).val) univ_nonempty
  choose a hmin using minimum
  let code : Subtype bad × Fin W → Bool × Fin m × Fin n × SymmetricGrid n m W :=
    fun ⟨u, x⟩ => (pos u, i u, a u, encodeDiagonal u.val (i u) (a u) x)
  have hinj : Function.Injective code := by
    rintro ⟨u, x⟩ ⟨v, y⟩ heq
    simp only [code, Prod.mk.injEq] at heq
    obtain ⟨hs, hi, ha, he⟩ := heq
    have hminv := hmin v
    rw [← hi, ← ha] at hminv he
    have hxy := congrFun₂ he (i u) s(a u, a u)
    refine Prod.ext (Subtype.ext ?_) (by simpa [encodeDiagonal] using hxy)
    have huv := shift_of_encodeDiagonal_eq (hmin u) hminv he
    have hvu := shift_of_encodeDiagonal_eq hminv (hmin u) he.symm
    have ht := hpos u v _ huv
    have hrev := hpos v u
    rw [← hi, ← hs] at hrev
    have ht' := hrev _ hvu
    apply eq_of_diagonalShift_zero huv
    split_ifs at ht ht' <;> omega
  have hc := Fintype.card_le_of_injective code hinj
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_subtype, ← mul_assoc] at hc
  rw [expect_eq_sum_div_card, ← sum_filter, sum_const, nsmul_one, card_univ,
    div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr (NeZero.pos W))]
  exact_mod_cast hc

end Optimlib
