module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Classical BigOperators

namespace Optimlib.AuxiliaryRows

variable {Ω α β : Type} [Fintype Ω] [Fintype α] [Fintype β]

theorem expect_all [DecidableEq α] (R : α → Ω → Prop) [∀ a b, Decidable (R a b)] :
    (𝔼 x : α → Ω, if ∀ a, R a (x a) then (1 : ℝ) else 0) =
      ∏ a, (𝔼 y : Ω, if R a y then (1 : ℝ) else 0) := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Nat.cast_pow, prod_div_distrib,
    prod_const, card_univ, Fintype.prod_sum, Fintype.prod_boole]

def restrictPair (s : Finset α) (t : Finset β) (x : α → Ω) (y : β → Ω) :
    (↥s ⊕ ↥t) → Ω :=
  Sum.elim (fun i => x i.val) (fun j => y j.val)

theorem expect_selected [Nonempty Ω] [DecidableEq α] [DecidableEq β] (s : Finset α) (t : Finset β)
    (f : (α → Ω) → (β → Ω) → ℝ) (g : ((↥s ⊕ ↥t) → Ω) → ℝ)
    (h : ∀ z : (↥s ⊕ ↥t) → Ω, (𝔼 x : α → Ω, 𝔼 y : β → Ω,
      f (fun a => if ha : a ∈ s then z (.inl ⟨a, ha⟩) else x a)
        (fun b => if hb : b ∈ t then z (.inr ⟨b, hb⟩) else y b)) ≤ g z) :
    (𝔼 x : α → Ω, 𝔼 y : β → Ω, f x y) ≤ 𝔼 z, g z := by
  let swap (u : ((↥s ⊕ ↥t) → Ω) × (α → Ω) × (β → Ω)) :=
    (restrictPair s t u.2.1 u.2.2,
      fun a => if ha : a ∈ s then u.1 (.inl ⟨a, ha⟩) else u.2.1 a,
      fun b => if hb : b ∈ t then u.1 (.inr ⟨b, hb⟩) else u.2.2 b)
  have hs : Function.Involutive swap := by
    rintro ⟨z, x, y⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext i
      cases i <;> simp [swap, restrictPair]
    · funext a
      by_cases ha : a ∈ s <;> simp [swap, restrictPair, ha]
    · funext b
      by_cases hb : b ∈ t <;> simp [swap, restrictPair, hb]
  have he := Fintype.expect_equiv (hs.toPerm swap) (fun u => f (swap u).2.1 (swap u).2.2)
    (fun u => f u.2.1 u.2.2) (fun _ => rfl)
  simp only [← univ_product_univ, expect_product, Fintype.expect_const] at he
  exact he.ge.trans (expect_le_expect fun z _ => h z)

end Optimlib.AuxiliaryRows
