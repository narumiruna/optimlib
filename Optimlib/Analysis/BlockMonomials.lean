module

public import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Sym.Card

@[expose] public section

set_option autoImplicit false

open Finset

namespace Optimlib.PolynomialCount

theorem card_le_of_weights {σ : Type} [Fintype σ] [DecidableEq σ] (S : Finset σ)
    {D C : ℕ} (hD : 1 ≤ D) (s : Finset (σ →₀ ℕ))
    (h : ∀ a ∈ s, Finsupp.weight (fun i => if i ∈ S then 1 else D) a ≤ Fintype.card σ * (D * C)) :
    s.card ≤ 2 ^ ((C + 1) * Fintype.card σ) * D ^ S.card := by
  let K := Fintype.card σ * C
  let q (a : s) (i : σ) := if i ∈ S then a.val i / D else a.val i
  let r (a : s) (i : S) : Fin D := ⟨a.val i % D, Nat.mod_lt _ hD⟩
  have hq (a : s) : ∑ i, q a i ≤ K := by
    refine Nat.le_of_mul_le_mul_right ?_ hD
    have ha := h _ a.property
    rw [Finsupp.weight_eq_sum] at ha
    unfold K
    rw [sum_mul, Nat.mul_assoc, Nat.mul_comm C]
    refine (sum_le_sum fun i _ => ?_).trans ha
    rw [smul_eq_mul]
    by_cases hi : i ∈ S
    · simpa [q, hi] using Nat.div_mul_le_self (a.val i) D
    · simp [q, hi]
  let pad (a : s) : {p : Option σ → ℕ // ∑ i, p i = K} :=
    ⟨fun i => i.elim (K - ∑ j, q a j) (q a), by
      rw [Fintype.sum_option]
      exact Nat.sub_add_cancel (hq a)⟩
  let e := (Sym.equivNatSumOfFintype (Option σ) K).symm
  let code (a : s) := (e (pad a), r a)
  have hinj : Function.Injective code := by
    intro a b hab
    obtain ⟨hp, hr⟩ := Prod.mk.inj hab
    apply Subtype.ext
    ext i
    have he : q a i = q b i := congrFun (congrArg Subtype.val (e.injective hp)) (some i)
    by_cases hi : i ∈ S
    · simp [q, hi] at he
      have hm : a.val i % D = b.val i % D := congrArg Fin.val (congrFun hr ⟨i, hi⟩)
      rw [← Nat.mod_add_div (a.val i) D, hm, he, Nat.mod_add_div]
    · simpa [q, hi] using he
  have hk : Fintype.card σ + 1 + K - 1 = (C + 1) * Fintype.card σ := by
    rw [Nat.add_right_comm, Nat.add_sub_cancel, Nat.succ_mul, Nat.mul_comm C, Nat.add_comm]
  have hc := Fintype.card_le_of_injective code hinj
  rw [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Sym.card_sym_eq_choose, Fintype.card_option, hk] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

end Optimlib.PolynomialCount
