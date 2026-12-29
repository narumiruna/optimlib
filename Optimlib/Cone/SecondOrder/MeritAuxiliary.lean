/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.JordanInequality
public import Optimlib.Cone.SecondOrder.Merit

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- Jordan multiplication by a fixed vector as a continuous linear map. -/
def socJordanMul (x : V) : V →L[ℝ] V where
  toFun := socJordanProduct x
  map_add' := socJordanProduct_add_right x
  map_smul' := fun a y => socJordanProduct_smul_right a x y
  cont := by unfold socJordanProduct; fun_prop

@[simp] theorem socJordanMul_apply (x y : V) :
    socJordanMul x y = socJordanProduct x y := rfl

private theorem socFBRoot_bounds (x y v : V) :
    ‖socJordanMul x v‖ ≤ ‖socJordanMul (socFBRoot x y) v‖ ∧
    ‖socJordanMul y v‖ ≤ ‖socJordanMul (socFBRoot x y) v‖ := by
  have h := socJordanProduct_norm_sq_add_le (socFBRoot_mem x y) (socSquare_socFBRoot x y) v
  exact ⟨le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h) (norm_nonneg _),
    le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans h) (norm_nonneg _)⟩

private theorem abs_inner_socFischerBurmeister_le (x y v : V) :
    |⟪socFischerBurmeister x y, v⟫| ≤ 3 * ‖socJordanMul (socFBRoot x y) v‖ := by
  have bound (u : V) : |⟪u, v⟫| ≤ ‖socJordanMul u v‖ := by
    have he : ‖socUnit E‖ = 1 := by simp [socUnit]
    simpa only [← socJordanProduct_inner_right, socJordanProduct_socUnit_right,
      socJordanMul_apply, he, one_mul]
      using abs_real_inner_le_norm (socUnit E) (socJordanProduct u v)
  obtain ⟨hx, hy⟩ := socFBRoot_bounds x y v
  rw [socFischerBurmeister_eq, inner_sub_left, inner_add_left]
  refine (abs_sub _ _).trans ?_
  linarith only [bound (socFBRoot x y), (bound x).trans hx, (bound y).trans hy,
    abs_add_le ⟪x, v⟫ ⟪y, v⟫]

/-- The auxiliary equation for the merit gradient has a uniformly bounded solution,
even when multiplication by the cone square root is singular. -/
theorem exists_socFBRoot_mul_eq [FiniteDimensional ℝ E] (x y : V) :
    ∃ h : V, socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y ∧ ‖h‖ ≤ 3 := by
  let L := (socJordanMul (socFBRoot x y)).toLinearMap
  have hsymm (u v : V) : ⟪L u, v⟫ = ⟪u, L v⟫ := socJordanProduct_inner_right _ _ _
  have hφ (v : V) : |⟪socFischerBurmeister x y, v⟫| ≤ 3 * ‖L v‖ :=
    abs_inner_socFischerBurmeister_le x y v
  -- Solve in the range of L by testing against the orthogonal complement of its square.
  have hmem : socFischerBurmeister x y ∈ LinearMap.range (L.comp L) := by
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range (L.comp L)),
      Submodule.mem_orthogonal']
    intro v hv
    have hzero : ⟪L (L v), v⟫ = 0 := (Submodule.mem_orthogonal _ _).mp hv _ ⟨v, rfl⟩
    rw [hsymm, inner_self_eq_zero] at hzero
    simpa [hzero] using hφ v
  obtain ⟨v, hv⟩ := hmem
  refine ⟨L v, hv, ?_⟩
  have h := hφ v
  rw [← hv, LinearMap.comp_apply, hsymm, real_inner_self_eq_norm_sq,
    abs_of_nonneg (sq_nonneg _), sq] at h
  by_cases hz : L v = 0
  · simp [hz]
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hz)

/-- The two products used in the gradient do not depend on the auxiliary solution. -/
theorem socFBRoot_mul_unique {x y h k : V}
    (hh : socJordanProduct (socFBRoot x y) h = socFischerBurmeister x y)
    (hk : socJordanProduct (socFBRoot x y) k = socFischerBurmeister x y) :
    socJordanProduct x h = socJordanProduct x k ∧ socJordanProduct y h = socJordanProduct y k := by
  simpa only [map_sub, socJordanMul_apply, hh, hk, sub_self, norm_zero, norm_le_zero_iff,
    sub_eq_zero] using socFBRoot_bounds x y (h - k)

end

end Optimlib
