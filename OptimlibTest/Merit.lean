/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

local notation "Ray" => EuclideanSpace ℝ (Fin 0)

/-- With no vector coordinates the SOC merit reduces to the scalar NCP merit. -/
theorem socFBMerit_fin_zero (a b : ℝ) :
    socFBMerit (WithLp.toLp 2 (a, (0 : Ray))) (WithLp.toLp 2 (b, 0)) =
      (Real.sqrt (a ^ 2 + b ^ 2) - (a + b)) ^ 2 / 2 := by
  rw [socFBMerit, socFischerBurmeister, socJordanSqrt,
    socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _), WithLp.prod_norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- Pairing the variable with zero gives the entire cone as the solution set. -/
theorem socFBMerit_minimizers_zero_right :
    minimizers (fun z : WithLp 2 (ℝ × ℝ) => socFBMerit z 0) Set.univ = secondOrderCone ℝ := by
  ext z
  rw [mem_minimizers_socFBMerit_iff (fun w => w) (fun _ => 0) ⟨0, by simp [socFBMerit_eq_zero_iff]⟩]
  simp [socComplementaritySet]

local notation "Tail" => fun i : Fin 2 => EuclideanSpace ℝ (Fin i.val)

/-- A scalar block and a two-dimensional block must both vanish for a diagonal pair. -/
theorem socFBMerit_diagonal_two_blocks (z : ∀ i, WithLp 2 (ℝ × Tail i)) :
    z ∈ minimizers (fun w => ∑ i, socFBMerit (w i) (w i)) Set.univ ↔ z = 0 := by
  rw [mem_minimizers_sum_socFBMerit_iff (H := Tail) (fun w => w) (fun w => w)
    ⟨0, by rw [sum_socFBMerit_eq_zero_iff]; simp [socComplementaritySet]⟩]
  constructor
  · exact fun h => funext fun i => inner_self_eq_zero.mp (h i).2.2
  · rintro rfl
    simp [socComplementaritySet]

/-- Both constant outputs belong to the cone, but they are not orthogonal. Every point
minimizes the merit, and no point attains zero. -/
theorem socFBMerit_constant_positive :
    let F := fun _ : ℝ => socUnit ℝ
    (∀ z, z ∈ minimizers (fun w => socFBMerit (F w) (F w)) Set.univ) ∧
      ∀ z, 0 < socFBMerit (F z) (F z) := by
  constructor
  · simp [mem_minimizers_iff, isMinOn_iff]
  · intro z
    exact lt_of_le_of_ne (socFBMerit_nonneg _ _)
      (Ne.symm (by simp [socFBMerit_eq_zero_iff, socUnit]))

end Optimlib.Examples

#print axioms Optimlib.socJordanProduct_inner_right
#print axioms Optimlib.socFBRoot
#print axioms Optimlib.socFBRoot_mem
#print axioms Optimlib.socSquare_socFBRoot
#print axioms Optimlib.socFischerBurmeister_eq
#print axioms Optimlib.socFBRoot_norm_sq
#print axioms Optimlib.socFBMerit
#print axioms Optimlib.socFBMerit_nonneg
#print axioms Optimlib.socFBMerit_eq_zero_iff
#print axioms Optimlib.mem_minimizers_socFBMerit_iff
#print axioms Optimlib.sum_socFBMerit_nonneg
#print axioms Optimlib.sum_socFBMerit_eq_zero_iff
#print axioms Optimlib.mem_minimizers_sum_socFBMerit_iff
#print axioms Optimlib.Examples.socFBMerit_fin_zero
#print axioms Optimlib.Examples.socFBMerit_minimizers_zero_right
#print axioms Optimlib.Examples.socFBMerit_diagonal_two_blocks
#print axioms Optimlib.Examples.socFBMerit_constant_positive
