/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

section SingleBoundary

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → Plane)
local notation "pt" => (WithLp.toLp 2 : ℝ × Plane → V)
local notation "Ω" => socComplementaritySet Plane
local notation "x" => pt (1, vec (1, 0))
local notation "d" => pt (1, vec (1, 1))
local notation "w" => socReflect x
local notation "e" => socUnit Plane

private theorem support_boundary : (x).fst = ‖(x).snd‖ := by
  norm_num [WithLp.prod_norm_eq_of_L2]

private theorem support_tangential : ⟪w, d⟫ = 0 := by
  norm_num [socReflect, WithLp.prod_inner_apply]

/-- Strictly inward velocities give zero on both axes. -/
theorem secondSupport_boundary_inward :
    socSecondSupport x 0 e 0 0 (-w) = 0 ∧ socSecondSupport 0 x 0 e (-w) 0 = 0 := by
  have he : 0 < ⟪w, e⟫ := by simp [socReflect, socUnit]
  have ht : (e, 0) ∈ posTangentConeAt Ω (x, 0) :=
    (mem_posTangentConeAt_socComplementaritySet_left support_boundary one_pos e 0).mpr
      (.inl ⟨(mem_posTangentConeAt_soc_boundary support_boundary one_pos e).mpr he.le, rfl⟩)
  have hn : (∃ τ : ℝ, 0 ≤ τ ∧ (0 : V) = -τ • w) ∧ ⟪-w, w⟫ ≤ 0 :=
    ⟨⟨0, le_rfl, by simp⟩, by simp⟩
  exact ⟨socSecondSupport_left_inward support_boundary one_pos he ht
    ((mem_regularNormalConeAt_socComplementarityPairs_left support_boundary one_pos _ _).mpr hn)
    (by simp), socSecondSupport_right_inward support_boundary one_pos he
    ((mem_posTangentConeAt_socComplementaritySet_swap x 0 e 0).mpr ht)
    ((mem_regularNormalConeAt_socComplementarityPairs_right support_boundary one_pos _ _).mpr hn)
    (by simp)⟩

/-- The stationary partner leaves only the curvature of the nonzero component. -/
theorem secondSupport_boundary_stationary : socSecondSupport x 0 d 0 (-w) (-w) = -1 := by
  rw [socSecondSupport_left support_boundary one_pos support_tangential]
  · norm_num [socReflect, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt]
  · exact (mem_posTangentConeAt_socComplementaritySet_left support_boundary one_pos d 0).mpr
      (.inr ⟨support_tangential, 0, le_rfl, by simp⟩)
  · exact (mem_regularNormalConeAt_socComplementarityPairs_left support_boundary one_pos _ _).mpr
      ⟨⟨1, zero_le_one, by simp⟩, by simp⟩
  · rw [inner_neg_left, support_tangential, inner_zero_right, neg_zero, add_zero]

/-- Both mixed terms are nonzero: the support is `-1 - 4 + 2`. -/
theorem secondSupport_boundary_moving : socSecondSupport x 0 d w (-w) d = ↑(-3 : ℝ) := by
  rw [socSecondSupport_left support_boundary one_pos support_tangential]
  · norm_num [socReflect, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply, Real.sq_sqrt]
  · exact (mem_posTangentConeAt_socComplementaritySet_left support_boundary one_pos d w).mpr
      (.inr ⟨support_tangential, 1, zero_le_one, by simp⟩)
  · exact (mem_regularNormalConeAt_socComplementarityPairs_left support_boundary one_pos _ _).mpr
      ⟨⟨1, zero_le_one, by simp⟩, (real_inner_comm _ _).trans_le support_tangential.le⟩
  · rw [inner_neg_left, real_inner_comm w d, support_tangential]
    simp

theorem secondSupport_boundary_swapped : socSecondSupport 0 x w d d (-w) = ↑(-3 : ℝ) := by
  rw [socSecondSupport_swap, secondSupport_boundary_moving]

/-- With zero curvature multiplier, the two mixed terms can give positive support. -/
theorem secondSupport_boundary_right_positive : socSecondSupport 0 x w d (-d) 0 = ↑(2 : ℝ) := by
  rw [socSecondSupport_right support_boundary one_pos support_tangential]
  · norm_num [socReflect, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply, Real.sq_sqrt]
  · exact (mem_posTangentConeAt_socComplementaritySet_right support_boundary one_pos w d).mpr
      (.inr ⟨support_tangential, 1, zero_le_one, by simp⟩)
  · refine (mem_regularNormalConeAt_socComplementarityPairs_right support_boundary one_pos _ _).mpr
      ⟨⟨0, le_rfl, by simp⟩, ?_⟩
    rw [inner_neg_left, real_inner_comm, support_tangential, neg_zero]
  · rw [inner_neg_left, real_inner_comm w d, support_tangential, inner_zero_left, neg_zero, add_zero]

/-- Dropping the mixed terms gives the wrong answer for this moving partner. -/
theorem secondSupport_boundary_not_curvature_only : socSecondSupport x 0 d w (-w) d ≠ -1 := by
  rw [secondSupport_boundary_moving, ← EReal.coe_one, ← EReal.coe_neg, Ne, EReal.coe_eq_coe_iff]
  norm_num

end SingleBoundary

end Optimlib.Examples

#print axioms Optimlib.socSecondSupport_swap
#print axioms Optimlib.socSecondSupport_left_inward
#print axioms Optimlib.socSecondSupport_left
#print axioms Optimlib.socSecondSupport_right_inward
#print axioms Optimlib.socSecondSupport_right
#print axioms Optimlib.Examples.secondSupport_boundary_inward
#print axioms Optimlib.Examples.secondSupport_boundary_stationary
#print axioms Optimlib.Examples.secondSupport_boundary_moving
#print axioms Optimlib.Examples.secondSupport_boundary_swapped
#print axioms Optimlib.Examples.secondSupport_boundary_right_positive
#print axioms Optimlib.Examples.secondSupport_boundary_not_curvature_only
