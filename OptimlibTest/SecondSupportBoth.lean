/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section BothNonzero

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → Plane)
local notation "pt" => (WithLp.toLp 2 : ℝ × Plane → V)
local notation "Ω" => socComplementaritySet Plane
local notation "X" => pt (1, vec (1, 0))
local notation "Y" => pt (2, vec (-2, 0))
local notation "D" => pt (0, vec (0, 1))
local notation "W" => (fun t : ℝ => pt (t, vec (-t, -2)))
local notation "U" => pt (1, vec (-1, 2))
local notation "N" => pt (1, vec (1, 1))

private theorem support_both_pair : (X, Y) ∈ Ω := by
  norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply,
    Real.sqrt_le_iff]

private theorem support_both_tangent (t : ℝ) : (D, W t) ∈ posTangentConeAt Ω (X, Y) := by
  rw [mem_posTangentConeAt_socComplementaritySet_both support_both_pair one_pos two_pos]
  refine ⟨?_, ?_, t, ?_⟩ <;>
    norm_num [WithLp.prod_inner_apply, socReflect, WithLp.ext_iff, Prod.ext_iff]

private theorem support_both_normal : WithLp.toLp 2 (U, N) ∈
    regularNormalConeAt (socComplementarityPairs Plane) (WithLp.toLp 2 (X, Y)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_both support_both_pair one_pos two_pos]
  rintro d w hd hw ⟨c, hc⟩
  have hs := congrArg (fun z : V => z.snd.snd) hc
  norm_num [WithLp.prod_inner_apply, socReflect] at hd hw hs ⊢
  linarith

/-- With radii one and two, the curvature contributes three and the coupling contributes `-2t`. -/
theorem secondSupport_both_coupled (t : ℝ) : socSecondSupport X Y D (W t) U N = ↑(3 - 2 * t) := by
  rw [socSecondSupport_both support_both_pair one_pos two_pos (support_both_tangent t)
    support_both_normal, EReal.coe_eq_coe_iff]
  norm_num [WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply]
  ring

theorem secondSupport_both_positive : socSecondSupport X Y D (W 1) U N = 1 := by
  rw [secondSupport_both_coupled]
  norm_num

/-- Omitting the coupling would give three instead of a negative support. -/
theorem secondSupport_both_negative :
    socSecondSupport X Y D (W 2) U N = -1 ∧ socSecondSupport X Y D (W 2) U N ≠ ↑(3 : ℝ) := by
  rw [secondSupport_both_coupled, ← EReal.coe_one, ← EReal.coe_neg, EReal.coe_eq_coe_iff,
    Ne, EReal.coe_eq_coe_iff]
  norm_num

/-- Evaluate the formula independently after exchanging the two cone factors. -/
theorem secondSupport_both_swapped : socSecondSupport Y X (W 2) D N U = -1 := by
  rw [socSecondSupport_both ((mem_socComplementaritySet_swap X Y).mpr support_both_pair)
    two_pos one_pos ((mem_posTangentConeAt_socComplementaritySet_swap X Y D (W 2)).mpr
      (support_both_tangent 2)) ((mem_regularNormalConeAt_socComplementarityPairs_swap
        support_both_pair U N).mpr support_both_normal)]
  norm_num [WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply, Real.sq_sqrt]

end BothNonzero

end Optimlib.Examples

#print axioms Optimlib.socSecondSupport_both
#print axioms Optimlib.Examples.secondSupport_both_coupled
#print axioms Optimlib.Examples.secondSupport_both_positive
#print axioms Optimlib.Examples.secondSupport_both_negative
#print axioms Optimlib.Examples.secondSupport_both_swapped
