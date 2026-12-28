/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section SecondSupport

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "e₀" => (WithLp.toLp 2 (1, 0) : V)
local notation "Ω" => socComplementaritySet ℝ
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))

theorem secondSupport_interior (d v : V) :
    socSecondSupport e₀ 0 d 0 0 v = 0 ∧ socSecondSupport 0 e₀ 0 d v 0 = 0 := by
  have hi : ‖(e₀).snd‖ < (e₀).fst := by simp
  exact ⟨socSecondSupport_interior_left hi
      ((mem_posTangentConeAt_socComplementaritySet_interior_left hi d 0).mpr rfl)
      ((mem_regularNormalConeAt_socComplementarityPairs_interior_left hi 0 v).mpr rfl),
    socSecondSupport_interior_right hi
      ((mem_posTangentConeAt_socComplementaritySet_interior_right hi 0 d).mpr rfl)
      ((mem_regularNormalConeAt_socComplementarityPairs_interior_right hi v 0).mpr rfl)⟩

private theorem support_axis : (e₀, (0 : V)) ∈ Ω :=
  ⟨by simp [mem_secondOrderCone], (secondOrderCone ℝ).zero_mem, by simp⟩

theorem secondSupport_origin :
    socSecondSupport 0 0 e₀ 0 0 (-e₀) = 0 := by
  exact socSecondSupport_zero
    ((mem_posTangentConeAt_socComplementaritySet_zero _ _).mpr support_axis)
    ((mem_regularNormalConeAt_socComplementarityPairs_zero _ _).mpr
      (by simp [mem_secondOrderCone])) (by simp)

/-- A regular normal not orthogonal to the velocity need not give zero support. -/
theorem secondSupport_not_orthogonal :
    pair (-e₀, 0) ∈ regularNormalConeAt (socComplementarityPairs ℝ) (pair (0, 0)) ∧
      socSecondSupport 0 0 e₀ 0 (-e₀) 0 ≠ 0 := by
  refine ⟨(mem_regularNormalConeAt_socComplementarityPairs_zero _ _).mpr
    (by simp [mem_secondOrderCone]), ?_⟩
  have hi : ‖(e₀).snd‖ < (e₀).fst := by simp
  have hacc : (-e₀, (0 : V)) ∈ secondOrderTangentSet Ω (0, 0) (e₀, 0) :=
    (mem_secondOrderTangentSet_socComplementaritySet_zero support_axis _ _).mpr
      ((mem_posTangentConeAt_socComplementaritySet_interior_left hi _ _).mpr rfl)
  apply ne_of_gt
  unfold socSecondSupport supportFunction
  refine lt_of_lt_of_le ?_ (le_iSup_of_le (pair (-e₀, 0)) (le_iSup_of_le
    ((mem_secondOrderTangentSet_socComplementarityPairs_iff _ _ _ _ _ _).mpr hacc) le_rfl))
  simp

end SecondSupport

end Optimlib.Examples

#print axioms Optimlib.mem_secondOrderTangentSet_socComplementarityPairs_iff
#print axioms Optimlib.socSecondSupport
#print axioms Optimlib.socSecondSupport_eq_of_max
#print axioms Optimlib.exists_mem_secondOrderTangentSet_socComplementaritySet
#print axioms Optimlib.socSecondSupport_interior_left
#print axioms Optimlib.socSecondSupport_interior_right
#print axioms Optimlib.socSecondSupport_zero
#print axioms Optimlib.isClosed_socComplementarityPairs
#print axioms Optimlib.socNondegenerate
#print axioms Optimlib.socMPCC_secondOrder
#print axioms Optimlib.Examples.secondSupport_interior
#print axioms Optimlib.Examples.secondSupport_origin
#print axioms Optimlib.Examples.secondSupport_not_orthogonal
