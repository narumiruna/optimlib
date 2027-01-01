import Optimlib

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib.Examples.AdaptiveSign

private def test (z : ℚ) (b : Bool) : AdaptiveSign := ⟨fun q => (z, q), fun _ => (b, 100)⟩

theorem threshold : (test (1 / 4) true).run 16 = (true, 3) := by
  rw [AdaptiveSign.run, show Nat.clog 2 16 = 4 by decide]
  norm_num [AdaptiveSign.runFrom, test, AdaptiveSign.radius]

theorem negative : (test (-1 / 4) false).run 16 = (false, 3) := by
  rw [AdaptiveSign.run, show Nat.clog 2 16 = 4 by decide]
  norm_num [AdaptiveSign.runFrom, test, AdaptiveSign.radius]

theorem zero (b : Bool) : (test 0 b).run 5 = (b, 107) := by
  rw [AdaptiveSign.run, show Nat.clog 2 5 = 3 by decide]
  norm_num [AdaptiveSign.runFrom, test, AdaptiveSign.radius]

theorem immediate (b : Bool) : (test 0 b).run 1 = (b, 100) := by
  simp [AdaptiveSign.run, AdaptiveSign.runFrom, test]

abbrev Pair := Fin 256 × Fin 256

noncomputable def density (u : Pair) : ℝ := if u.1 = u.2 then 256 else 0

def cost (u : Pair) : ℕ := if u = (0, 0) then 2 else 1

theorem diagonal_law :
    (𝔼 u, if 1 < cost u then density u else 0) ≤ (4 ^ 2 : ℝ)⁻¹ ∧
    (𝔼 u, density u * (cost u : ℝ) ^ 2) ≤ 1 + (4 : ℝ)⁻¹ := by
  have hw (u : Pair) : 0 ≤ density u := by unfold density; split <;> norm_num
  have hm : (𝔼 u, density u) = 1 := by
    rw [expect_eq_sum_div_card, Fintype.sum_prod_type]
    norm_num [density, Fintype.card_prod, Pair]
  have h₂ : (𝔼 u, (density u) ^ 2) ≤ (4 : ℝ) ^ 4 := by
    rw [expect_eq_sum_div_card, Fintype.sum_prod_type]
    norm_num [density, ite_pow, Fintype.card_prod, Pair]
  have hb : (𝔼 u : Pair, if u = (0, 0) then (1 : ℝ) else 0) ≤ (4 ^ 8 : ℝ)⁻¹ := by
    rw [expect_eq_sum_div_card]
    norm_num [Fintype.card_prod, Pair]
  simpa using weighted_tail_moment_le cost density (fun u => u = (0, 0))
    (r := 2) (S := 1) (D := 2) (by norm_num : (0 : ℝ) < 4) hw hm h₂ hb
    (fun u hu => by simp [cost, hu]) (fun u => by unfold cost; split <;> decide) (by norm_num)

end Optimlib.Examples.AdaptiveSign

#print axioms Optimlib.AdaptiveSign.radius
#print axioms Optimlib.AdaptiveSign.runFrom
#print axioms Optimlib.AdaptiveSign.run
#print axioms Optimlib.AdaptiveSign.Accurate
#print axioms Optimlib.AdaptiveSign.CostBound
#print axioms Optimlib.AdaptiveSign.budget
#print axioms Optimlib.AdaptiveSign.run_correct
#print axioms Optimlib.AdaptiveSign.run_cost_le
#print axioms Optimlib.AdaptiveSign.run_cost_bounds
#print axioms Optimlib.weighted_tail_moment_le
#print axioms Optimlib.conditionalWeight
#print axioms Optimlib.conditionalWeight_nonneg
#print axioms Optimlib.expect_conditionalWeight_mul
#print axioms Optimlib.expect_conditionalWeight
#print axioms Optimlib.expect_conditionalWeight_sq
#print axioms Optimlib.conditional_tail_moment_le
#print axioms Optimlib.fixedBits
#print axioms Optimlib.mem_fixedBits
#print axioms Optimlib.fixedBits_nonempty
#print axioms Optimlib.dens_fixedBits
#print axioms Optimlib.fixedBits_tail_moment_le
#print axioms Optimlib.Examples.AdaptiveSign.threshold
#print axioms Optimlib.Examples.AdaptiveSign.negative
#print axioms Optimlib.Examples.AdaptiveSign.zero
#print axioms Optimlib.Examples.AdaptiveSign.immediate
#print axioms Optimlib.Examples.AdaptiveSign.cost
#print axioms Optimlib.Examples.AdaptiveSign.diagonal_law
