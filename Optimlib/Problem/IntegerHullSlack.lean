/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.IntegerHull
public import Optimlib.Problem.LinearProgram
public import Optimlib.Problem.Reformulation

/-!
# Inequality systems in LP standard form

Adding the slack `b - A x` gives a cost-preserving bijection onto the
standard-form feasible set. Its zero objective coefficient forces the
multiplier of `A x ≤ b` to be nonpositive in the maximizing dual.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {m n : Type*} [Fintype n] [Fintype m]

namespace LPSlack

local notation "X" => EuclideanSpace ℝ n
local notation "Y" => EuclideanSpace ℝ m
local notation "W" => EuclideanSpace ℝ (n ⊕ m)

/-- The standard-form constraint operator `(x, s) ↦ A x + s`. -/
def op (A : X →L[ℝ] Y) : W →L[ℝ] Y :=
  (A.coprod (ContinuousLinearMap.id ℝ Y)).comp EuclideanSpace.sumEquivProd.toContinuousLinearMap

/-- Add the slack `b - A x`. -/
def lift (A : X →L[ℝ] Y) (b : Y) (x : X) : W :=
  EuclideanSpace.sumEquivProd.symm (x, b - A x)

/-- Remove the slack coordinates. -/
def proj (w : W) : X := (EuclideanSpace.sumEquivProd w).1

/-- Extend a cost by zero on the slack coordinates. -/
def cost (c : X) : W := EuclideanSpace.sumEquivProd.symm (c, (0 : Y))

variable {A : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m} {b : EuclideanSpace ℝ m}
  {c x : EuclideanSpace ℝ n} {w : EuclideanSpace ℝ (n ⊕ m)}

private theorem nonneg_split (w : W) :
    0 ≤ w ↔ 0 ≤ proj w ∧ 0 ≤ (EuclideanSpace.sumEquivProd w).2 := by
  refine ⟨fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩, ?_⟩
  rintro ⟨hx, hs⟩ (i | j)
  · exact hx i
  · exact hs j

/-- Projecting a lifted point recovers its original coordinates. -/
@[simp] theorem proj_lift (A : X →L[ℝ] Y) (b : Y) (x : X) : proj (lift A b x) = x := rfl

/-- The slack is uniquely determined on the standard-form feasible set. -/
theorem lift_proj (hw : w ∈ lpFeasible (op A) b) : lift A b (proj w) = w := by
  rw [mem_lpFeasible_iff] at hw
  rw [lift, ContinuousLinearEquiv.symm_apply_eq]
  exact Prod.ext rfl (sub_eq_iff_eq_add'.mpr hw.1.symm)

/-- Nonnegativity of the slack is exactly the original inequality. -/
theorem lift_mem_lpFeasible_iff :
    lift A b x ∈ lpFeasible (op A) b ↔ 0 ≤ x ∧ A x ≤ b := by
  rw [mem_lpFeasible_iff, nonneg_split]
  change A x + (b - A x) = b ∧ 0 ≤ x ∧ 0 ≤ b - A x ↔ _
  rw [add_sub_cancel, and_iff_right rfl, sub_nonneg]

/-- Standard-form feasible points project onto precisely the original feasible set. -/
theorem proj_image_lpFeasible (A : X →L[ℝ] Y) (b : Y) :
    proj '' lpFeasible (op A) b = {x : X | 0 ≤ x ∧ A x ≤ b} := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact lift_mem_lpFeasible_iff.mp (by rw [lift_proj hw]; exact hw)
  · intro hx
    exact ⟨lift A b x, lift_mem_lpFeasible_iff.mpr hx, proj_lift A b x⟩

private theorem inner_split (x : X) (s : Y) (w : W) :
    ⟪EuclideanSpace.sumEquivProd.symm (x, s), w⟫ =
      ⟪x, proj w⟫ + ⟪s, (EuclideanSpace.sumEquivProd w).2⟫ := by
  rw [PiLp.inner_apply, Fintype.sum_sum_type, PiLp.inner_apply, PiLp.inner_apply]
  rfl

/-- The extended cost depends only on the projected point. -/
theorem inner_cost (c : X) (w : W) : ⟪cost c, w⟫ = ⟪c, proj w⟫ := by
  rw [cost, inner_split, inner_zero_left, add_zero]

/-- The adjoint sends `y` to `(A* y, y)`. -/
theorem adjoint_op (A : X →L[ℝ] Y) (y : Y) :
    (op A).adjoint y = EuclideanSpace.sumEquivProd.symm (A.adjoint y, y) := by
  apply ext_inner_right ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_left, inner_split, ContinuousLinearMap.adjoint_inner_left]
  exact inner_add_right y (A (proj w)) (EuclideanSpace.sumEquivProd w).2

/-- The maximizing dual uses `y ≤ 0` for upper bounds on the primal rows. -/
theorem lpDualFeasible_eq (A : X →L[ℝ] Y) (c : X) :
    lpDualFeasible (op A) (cost c) = {y : Y | A.adjoint y ≤ c ∧ y ≤ 0} := by
  ext y
  rw [mem_lpDualFeasible_iff, adjoint_op, cost, ← map_sub, nonneg_split]
  change 0 ≤ c - A.adjoint y ∧ 0 ≤ (0 : Y) - y ↔ _
  rw [sub_nonneg, sub_nonneg]
  rfl

/-- Adding slacks preserves the extended value, including infeasibility and unboundedness. -/
theorem optimalValue_eq (A : X →L[ℝ] Y) (b : Y) (c : X) :
    optimalValue (fun w => ⟪cost c, w⟫) (lpFeasible (op A) b) =
      optimalValue (fun x => ⟪c, x⟫) {x : X | 0 ≤ x ∧ A x ≤ b} :=
  optimalValue_eq_of_image_eq (proj_image_lpFeasible A b) fun w _ => inner_cost c w

/-- Standard-form LP duality gives attainment on both sides of the inequality formulation. -/
theorem strong_duality (hne : {x : X | 0 ≤ x ∧ A x ≤ b}.Nonempty)
    (hb : BddBelow ((fun x => ⟪c, x⟫) '' {x : X | 0 ≤ x ∧ A x ≤ b})) :
    ∃ x ∈ minimizers (fun x => ⟪c, x⟫) {x : X | 0 ≤ x ∧ A x ≤ b},
      ∃ y ∈ minimizers (fun y => -⟪b, y⟫) {y : Y | A.adjoint y ≤ c ∧ y ≤ 0},
        ⟪c, x⟫ = ⟪b, y⟫ := by
  have he := proj_image_lpFeasible A b
  have hs : (lpFeasible (op A) b).Nonempty := by
    rw [← Set.image_nonempty (f := proj), he]
    exact hne
  have hg : ∀ w ∈ lpFeasible (op A) b, ⟪cost c, w⟫ = ⟪c, proj w⟫ := fun w _ => inner_cost c w
  have hv : BddBelow ((fun w => ⟪cost c, w⟫) '' lpFeasible (op A) b) := by
    rw [values_eq_of_image_eq (f := fun x => ⟪c, x⟫) he hg]
    exact hb
  obtain ⟨w, hw, y, hy, hgap⟩ := lp_strong_duality hs hv
  rw [lpDualFeasible_eq] at hy
  refine ⟨proj w, ?_, y, hy, (inner_cost c w).symm.trans hgap⟩
  rw [← image_minimizers_eq_of_image_eq (g := fun w => ⟪cost c, w⟫) he hg]
  exact Set.mem_image_of_mem _ hw

end LPSlack

open Matrix IntegerPolyhedron

/-- For the integer-data relaxation, the recession test gives a primal optimum
and a matching nonpositive multiplier with `Aᵀ y ≤ c`. -/
theorem IntegerPolyhedron.strong_duality_of_recessionCone {A : Matrix m n ℤ} {b : m → ℤ}
    {c : EuclideanSpace ℝ n} (hne : (P A b).Nonempty)
    (hd : ∀ d ∈ recessionCone (P A b), 0 ≤ ⟪c, d⟫) :
    ∃ x ∈ minimizers (fun x => ⟪c, x⟫) (P A b),
      ∃ y ∈ minimizers (fun y => -⟪ι b, y⟫)
        {y : EuclideanSpace ℝ m | (A.map (Int.castRingHom ℝ))ᵀ *ᵥ y.ofLp ≤ c.ofLp ∧ y ≤ 0},
        ⟪c, x⟫ = ⟪ι b, y⟫ := by
  classical
  have hb := ((isPolyhedralSet_P A b).bddBelow_inner_iff hne c).mpr hd
  have h := LPSlack.strong_duality
    (A := (A.map (Int.castRingHom ℝ)).toEuclideanLin.toContinuousLinearMap)
    (b := ι b) (c := c) hne hb
  rw [← LinearMap.adjoint_toContinuousLinearMap, ← toEuclideanLin_conjTranspose_eq_adjoint,
    conjTranspose_eq_transpose_of_trivial] at h
  exact h

end

end Optimlib
