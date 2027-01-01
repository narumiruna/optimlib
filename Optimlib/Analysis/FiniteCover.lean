module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib

theorem expect_le_of_finite_cover {Ω R : Type*} [Fintype Ω] [Fintype R]
    (bad : Ω → Prop) [DecidablePred bad] (event : R → Ω → Prop)
    [∀ r, DecidablePred (event r)] {p : ℝ}
    (hcover : ∀ u, bad u → ∃ r, event r u)
    (h : ∀ r, (𝔼 u, if event r u then (1 : ℝ) else 0) ≤ p) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ Fintype.card R * p := by
  let E (u : Ω) (r : R) := if event r u then (1 : ℝ) else 0
  have hE (u : Ω) (r : R) : 0 ≤ E u r := by unfold E; split <;> simp
  have hu (u : Ω) : (if bad u then (1 : ℝ) else 0) ≤ ∑ r, E u r := by
    split
    · rename_i h
      obtain ⟨r, hr⟩ := hcover u h
      simpa only [E, ite_eq_left hr] using
        (single_le_sum (f := E u) (fun i _ => hE u i) (mem_univ r))
    · exact sum_nonneg fun r _ => hE u r
  refine (expect_le_expect fun u _ => hu u).trans ?_
  rw [expect_sum_comm, ← card_univ, ← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ p fun r _ => h r

end Optimlib
