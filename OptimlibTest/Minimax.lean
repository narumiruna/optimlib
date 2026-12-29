/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- Matching pennies: the column player receives one unit on a match and pays one otherwise. -/
noncomputable def matchingPennies (i j : Bool) : ℝ := if i = j then 1 else -1

/-- The column player can match any fixed row, and the row player can avoid any fixed column. -/
theorem matchingPennies_no_pure_saddle :
    ¬ ∃ i j, IsSaddlePointOn Set.univ Set.univ matchingPennies i j := by
  rintro ⟨i, j, h⟩
  have hle := h (!j) (Set.mem_univ _) i (Set.mem_univ _)
  cases j <;> norm_num [matchingPennies] at hle

/-- Mixing equally between heads and tails is feasible and optimal for both players. -/
theorem matchingPennies_uniform_saddle :
    let u : Bool → ℝ := fun _ => 1 / 2
    u ∈ mixedStrategies Bool ∧ IsSaddlePointOn (mixedStrategies Bool) (mixedStrategies Bool)
      (mixedPayoff matchingPennies) u u := by
  intro u
  constructor
  · norm_num [mixedStrategies, u, Fintype.sum_bool]
  · intro p _ q _
    apply le_of_eq
    norm_num [mixedPayoff, Fintype.sum_bool, u, matchingPennies]
    ring

/-- The minimax and maximin values of matching pennies are both zero. -/
theorem matchingPennies_value :
    (⨅ p ∈ mixedStrategies Bool, ⨆ q ∈ mixedStrategies Bool,
      (mixedPayoff matchingPennies p q : EReal)) = 0 ∧
    (⨆ q ∈ mixedStrategies Bool, ⨅ p ∈ mixedStrategies Bool,
      (mixedPayoff matchingPennies p q : EReal)) = 0 := by
  obtain ⟨hu, hs⟩ := matchingPennies_uniform_saddle
  have hz : mixedPayoff matchingPennies (fun _ => 1 / 2) (fun _ => 1 / 2) = 0 := by
    norm_num [mixedPayoff, Fintype.sum_bool, matchingPennies]
  simpa only [hz, EReal.coe_zero] using mixedPayoff_saddle_value matchingPennies hu hu hs

end Optimlib.Examples

#print axioms Optimlib.mixedStrategies
#print axioms Optimlib.mixedStrategies_nonempty
#print axioms Optimlib.isCompact_mixedStrategies
#print axioms Optimlib.convex_mixedStrategies
#print axioms Optimlib.mixedPayoff
#print axioms Optimlib.continuous_mixedPayoff
#print axioms Optimlib.convexOn_mixedPayoff_left
#print axioms Optimlib.concaveOn_mixedPayoff_right
#print axioms Optimlib.exists_saddlePoint_mixedPayoff
#print axioms Optimlib.mixedPayoff_saddle_value
#print axioms Optimlib.mixedPayoff_minimax
#print axioms Optimlib.Examples.matchingPennies
#print axioms Optimlib.Examples.matchingPennies_no_pure_saddle
#print axioms Optimlib.Examples.matchingPennies_uniform_saddle
#print axioms Optimlib.Examples.matchingPennies_value
