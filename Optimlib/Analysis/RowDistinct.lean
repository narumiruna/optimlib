module

public import Optimlib.Analysis.AuxiliaryRows
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

open Finset
open scoped Classical BigOperators

namespace Optimlib.AuxiliaryRows

variable {M : ℕ} [NeZero M] {Ω : Type} [Fintype Ω] [Nonempty Ω] {Θ : Type}

theorem distinct_sample_le (R : Θ → Fin M → Ω → Prop) (P : Θ → Prop) :
    (𝔼 x : Fin M → Ω, if ∃ θ, P θ ∧ ∀ a, R θ a (x a) then (1 : ℝ) else 0) ≤
      Real.exp M * (𝔼 y : Fin M → Fin M × Ω,
        if ∃ θ, P θ ∧ ∀ a, R θ (y a).1 (y a).2 then (1 : ℝ) else 0) := by
  let f (x : Fin M → Ω) := if ∃ θ, P θ ∧ ∀ a, R θ a (x a) then (1 : ℝ) else 0
  let g (y : Fin M → Fin M × Ω) :=
    if ∃ θ, P θ ∧ ∀ a, R θ (y a).1 (y a).2 then (1 : ℝ) else 0
  have hg (y) : 0 ≤ g y := by unfold g; split <;> simp
  have hsum : (M.factorial : ℝ) * ∑ x, f x ≤ ∑ y, g y := by
    let e := Equiv.arrowProdEquivProdArrow (Fin M) (fun _ => Fin M) (fun _ => Ω)
    rw [← e.symm.sum_comp g, Fintype.sum_prod_type]
    calc
      _ = ∑ _σ : Equiv.Perm (Fin M), ∑ x, f x := by
        rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum_of_injOn (fun σ => ⇑σ) Equiv.coe_fn_injective.injOn
          (subset_univ _) ?_ (fun _ _ _ => sum_nonneg fun _ _ => hg _)
        intro σ _
        refine le_of_eq (Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl Ω)) _ _ ?_)
        intro x
        have h (θ) : (∀ a, R θ a (x a)) ↔ ∀ a, R θ (σ a) (x (σ a)) :=
          σ.surjective.forall
        simp only [f, h]
        rfl
  change (𝔼 x, f x) ≤ Real.exp M * (𝔼 y, g y)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (distinct_cost M)
    (expect_nonneg fun y _ => hg y))
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_mul, mul_pow]
  have hM : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  field_simp
  rwa [mul_comm _ (M.factorial : ℝ)]

end Optimlib.AuxiliaryRows
