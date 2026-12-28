/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- Empty products have no constraints, and their only vector is zero. -/
theorem productCone_empty (K : Fin 0 → ProperCone ℝ ℝ) (x : EuclideanSpace ℝ (Fin 0)) :
    ProperCone.innerDual (productCone K : Set (EuclideanSpace ℝ (Fin 0))) = productCone K ∧
      coneProjection (productCone K) x = 0 ∧ ⟪x, x⟫ = 0 := by
  rw [innerDual_productCone, coneProjection_productCone, PiLp.inner_apply]
  refine ⟨?_, Subsingleton.elim _ _, by simp⟩
  congr 1
  funext i
  exact Fin.elim0 i

/-- With a single nonnegative ray, the positive dual contains 2 and -3 projects to 0. -/
theorem productCone_single_ray :
    let K := fun _ : Fin 1 => ProperCone.nonneg ℝ ℝ
    (!₂[2] : EuclideanSpace ℝ (Fin 1)) ∈ ProperCone.innerDual (productCone K) ∧
      coneProjection (productCone K) (!₂[-3] : EuclideanSpace ℝ (Fin 1)) = 0 := by
  dsimp only
  rw [innerDual_productCone, mem_productCone]
  constructor
  · intro i
    rw [ProperCone.mem_innerDual]
    intro x hx
    simp only [SetLike.mem_coe, ProperCone.mem_nonneg] at hx
    simp [hx]
  · ext i
    rw [coneProjection_productCone_apply, coneProjection_eq_iff_inner_le_zero]
    simp only [ProperCone.mem_nonneg]
    refine ⟨le_rfl, ?_⟩
    intro w hw
    simp [hw]

local notation "Block" => fun i : Fin 2 => EuclideanSpace ℝ (Fin (i.val + 1))

/-- A full line and a zero cone in a plane have opposite effects on the two blocks. -/
theorem productCone_line_plane (x : PiLp 2 Block) :
    let K : ∀ i, ProperCone ℝ (Block i) := fun i => if i = 0 then ⊤ else ⊥
    (x ∈ ProperCone.innerDual (productCone K) ↔ x 0 = 0) ∧
      coneProjection (productCone K) x 0 = x 0 ∧ coneProjection (productCone K) x 1 = 0 ∧
      ⟪x, x⟫ = ⟪x 0, x 0⟫ + ⟪x 1, x 1⟫ := by
  dsimp only
  rw [innerDual_productCone, mem_productCone, coneProjection_productCone_apply,
    coneProjection_productCone_apply, PiLp.inner_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, ?_, rfl⟩
  · rw [Fin.forall_fin_two]
    change (x 0 ∈ ProperCone.innerDual Set.univ ∧ _) ↔ _
    rw [ProperCone.innerDual_univ]
    simp
  · rw [coneProjection_eq_iff_inner_le_zero]
    exact ⟨Set.mem_univ _, by simp⟩
  · rw [coneProjection_eq_iff_inner_le_zero]
    simp

/-- The ℓ² product uses the sum of squares, not the maximum of the block norms. -/
theorem productCone_norm_ne_max :
    ‖(!₂[3, 4] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 ≠ max ‖(3 : ℝ)‖ ‖(4 : ℝ)‖ ^ 2 := by
  norm_num [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]

end Optimlib.Examples

#print axioms Optimlib.productCone
#print axioms Optimlib.mem_productCone
#print axioms Optimlib.innerDual_productCone
#print axioms Optimlib.coneProjection_productCone
#print axioms Optimlib.coneProjection_productCone_apply
#print axioms Optimlib.Examples.productCone_empty
#print axioms Optimlib.Examples.productCone_single_ray
#print axioms Optimlib.Examples.productCone_line_plane
#print axioms Optimlib.Examples.productCone_norm_ne_max
