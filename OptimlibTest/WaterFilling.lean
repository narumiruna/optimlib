/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.WaterFilling

open Optimlib.WaterFilling

private def offsets : Fin 3 → ℝ := ![1, 2, 3]

private theorem offsets_pos (i : Fin 3) : 0 < offsets i := by
  fin_cases i <;> norm_num [offsets]

private theorem level_two : ∑ i, allocation offsets 2 i = 1 := by
  norm_num [Fin.sum_univ_three, allocation, offsets]

/-- The second channel lies exactly at the threshold. Only the third has
strictly positive multiplier, even though both receive zero power. -/
theorem three_channels :
    (∀ w, ∑ i, allocation offsets w i = 1 ↔ w = 2) ∧
      allocation offsets 2 = WithLp.toLp 2 ![1, 0, 0] ∧
      multiplier offsets 2 1 = 0 ∧ 0 < multiplier offsets 2 2 ∧
      minimizers (objective offsets) (probabilitySimplex (Fin 3)) =
        {WithLp.toLp 2 ![1, 0, 0]} := by
  have he : allocation offsets 2 = WithLp.toLp 2 ![1, 0, 0] := by
    ext i
    fin_cases i <;> norm_num [allocation, offsets]
  refine ⟨fun w => ⟨fun hw => (existsUnique_level offsets_pos).unique hw level_two,
    fun h => h.symm ▸ level_two⟩, he, ?_, ?_, ?_⟩
  · norm_num [multiplier, allocation, offsets]
  · norm_num [multiplier, allocation, offsets]
  · rw [minimizers_eq_singleton offsets_pos level_two, he]

/-- Flipping the channel multipliers violates dual feasibility, regardless
of which equality multiplier one tries. -/
theorem reversed_sign_fails (ν : EuclideanSpace ℝ Unit) :
    ¬ Mixed.KKT (domain offsets) (objective offsets)
      (Empty.elim : Empty → EuclideanSpace ℝ (Fin 3) → ℝ)
      (-ContinuousLinearMap.id ℝ _) 0 (budget (Fin 3)) (WithLp.toLp 2 fun _ => 1)
      (allocation offsets 2) 0 (-multiplier offsets 2) ν := by
  intro hk
  have h : 0 ≤ -multiplier offsets 2 2 := hk.affine_nonneg 2
  exact (three_channels.2.2.2.1).not_ge (neg_nonneg.mp h)

/-- Equal offsets split the budget evenly in the maximization formulation. -/
theorem two_equal_channels :
    let α := fun _ : Fin 2 => (1 : ℝ)
    (∀ w, ∑ i, allocation α w i = 1 ↔ w = 3 / 2) ∧
      ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ probabilitySimplex (Fin 2) ∧
        IsMaxOn (fun y : EuclideanSpace ℝ (Fin 2) => ∑ i, Real.log (α i + y i))
          (probabilitySimplex (Fin 2)) x ↔ x = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  intro α
  have hα (i : Fin 2) : 0 < α i := one_pos
  have hw : ∑ i, allocation α (3 / 2) i = 1 := by
    norm_num [Fin.sum_univ_two, allocation, α]
  refine ⟨fun w => ⟨fun h => (existsUnique_level hα).unique h hw, fun h => h.symm ▸ hw⟩, ?_⟩
  have he : allocation α (3 / 2) = WithLp.toLp 2 ![1 / 2, 1 / 2] := by
    ext i
    fin_cases i <;> norm_num [allocation, α]
  intro x
  rw [maximizer_iff hα hw, he]

end Optimlib.Examples.WaterFilling

#print axioms Optimlib.WaterFilling.domain
#print axioms Optimlib.WaterFilling.objective
#print axioms Optimlib.WaterFilling.allocation
#print axioms Optimlib.WaterFilling.multiplier
#print axioms Optimlib.WaterFilling.budget
#print axioms Optimlib.WaterFilling.strictConvexOn_objective
#print axioms Optimlib.WaterFilling.hasGradientAt_objective
#print axioms Optimlib.WaterFilling.existsUnique_level
#print axioms Optimlib.WaterFilling.level_pos
#print axioms Optimlib.WaterFilling.multiplier_nonneg
#print axioms Optimlib.WaterFilling.complementary
#print axioms Optimlib.WaterFilling.simplex_subset_domain
#print axioms Optimlib.WaterFilling.feasibleSet_eq
#print axioms Optimlib.WaterFilling.kkt
#print axioms Optimlib.WaterFilling.minimizers_eq_singleton
#print axioms Optimlib.WaterFilling.maximizer_iff
#print axioms Optimlib.Examples.WaterFilling.three_channels
#print axioms Optimlib.Examples.WaterFilling.reversed_sign_fails
#print axioms Optimlib.Examples.WaterFilling.two_equal_channels
