/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples

/-- The polar exchanges the full space and the zero cone. -/
theorem conePolar_univ_and_zero :
    conePolar (Set.univ : Set ℝ) = ⊥ ∧ conePolar ({0} : Set ℝ) = ⊤ := by
  constructor <;> apply ProperCone.ext <;> intro y <;> rw [mem_conePolar]
  · rw [ProperCone.mem_bot]
    exact ⟨fun h => real_inner_self_nonpos.mp (h y (Set.mem_univ _)), by rintro rfl; simp⟩
  · exact ⟨fun _ => Set.mem_univ _, by simp⟩

/-- At the two extreme cones exactly one projection carries the input. -/
theorem moreau_top_bot (z : ℝ) :
    coneProjection (⊤ : ProperCone ℝ ℝ) z = z ∧ coneProjection (⊥ : ProperCone ℝ ℝ) (-z) = 0 := by
  have hd : ProperCone.innerDual ((⊤ : ProperCone ℝ ℝ) : Set ℝ) = ⊥ := ProperCone.innerDual_univ
  rw [← hd]
  exact moreau_decomposition_unique ⊤ (sub_zero z).symm (Set.mem_univ _)
    (ProperCone.innerDual _).zero_mem (inner_zero_right z)

/-- Positive and negative coordinates go to different projections. -/
theorem moreau_orthant :
    let z : EuclideanSpace ℝ (Fin 3) := !₂[-3, 0, 2]
    let K := nonnegOrthant (Fin 3)
    coneProjection K z = !₂[0, 0, 2] ∧
      coneProjection (ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin 3)))) (-z) =
        !₂[3, 0, 0] := by
  dsimp only
  rw [innerDual_nonnegOrthant, coneProjection_nonnegOrthant, coneProjection_nonnegOrthant]
  constructor <;> ext i <;> change max _ (0 : ℝ) = _ <;> fin_cases i <;> norm_num

/-- Moreau's signs agree with both spectral parts and the negative SOC. -/
theorem moreau_secondOrderCone (z : WithLp 2 (ℝ × ℝ)) :
    let K := (secondOrderCone ℝ : Set (WithLp 2 (ℝ × ℝ)))
    (conePolar K : Set (WithLp 2 (ℝ × ℝ))) = -K ∧
      z = socPosPart z - socNegPart z ∧ ⟪socPosPart z, socNegPart z⟫ = 0 := by
  refine ⟨?_, ?_⟩
  · rw [conePolar_eq_neg_innerDual, innerDual_secondOrderCone]
  · have h := moreau_decomposition (secondOrderCone ℝ) z
    rwa [innerDual_secondOrderCone, coneProjection_secondOrderCone_neg_eq_socNegPart,
      coneProjection_secondOrderCone_eq_socPosPart] at h

end Optimlib.Examples

#print axioms Optimlib.conePolar
#print axioms Optimlib.mem_conePolar
#print axioms Optimlib.conePolar_eq_neg_innerDual
#print axioms Optimlib.conePolar_conePolar
#print axioms Optimlib.moreau_decomposition_unique
#print axioms Optimlib.moreau_decomposition
#print axioms Optimlib.nonnegOrthant
#print axioms Optimlib.mem_nonnegOrthant
#print axioms Optimlib.innerDual_nonnegOrthant
#print axioms Optimlib.coneProjection_nonnegOrthant
#print axioms Optimlib.Examples.conePolar_univ_and_zero
#print axioms Optimlib.Examples.moreau_top_bot
#print axioms Optimlib.Examples.moreau_orthant
#print axioms Optimlib.Examples.moreau_secondOrderCone
