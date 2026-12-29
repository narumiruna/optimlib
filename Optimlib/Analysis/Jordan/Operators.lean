/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Algebra.Jordan.Basic

/-!
# Multiplication operators of a Euclidean Jordan algebra

The multiplication need not be the ambient multiplication of the space.
We install it only inside the proof that uses Mathlib's polarized identity.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

include h in
theorem add_right (x y z : E) : prod x (y + z) = prod x y + prod x z := by
  rw [h.comm, h.add_left, h.comm y, h.comm z]

include h in
theorem smul_right (a : ℝ) (x y : E) : prod x (a • y) = a • prod x y := by
  rw [h.comm, h.smul_left, h.comm y]

/-- Left multiplication, linear in both arguments. -/
noncomputable def leftMul : E →ₗ[ℝ] Module.End ℝ E where
  toFun x := { toFun := prod x, map_add' := h.add_right x, map_smul' := fun a => h.smul_right a x }
  map_add' x y := LinearMap.ext (h.add_left x y)
  map_smul' a x := LinearMap.ext (h.smul_left a x)

@[simp] theorem leftMul_apply (x y : E) : h.leftMul x y = prod x y := rfl

include h in
theorem zero_left (x : E) : prod 0 x = 0 := by
  simpa using h.smul_left 0 0 x

include h in
theorem zero_right (x : E) : prod x 0 = 0 := by rw [h.comm, h.zero_left]

include h in
theorem unit_left (x : E) : prod e x = x := by rw [h.comm, h.unit_right]

theorem leftMul_unit : h.leftMul e = 1 := LinearMap.ext h.unit_left

theorem leftMul_injective : Function.Injective h.leftMul := by
  intro x y hxy
  simpa only [leftMul_apply, h.unit_right] using LinearMap.congr_fun hxy e

theorem leftMul_isSymmetric (x : E) : (h.leftMul x).IsSymmetric := by
  intro y z
  rw [leftMul_apply, leftMul_apply, h.comm x y, h.inner]

include h in
theorem sum_squares_inner_unit {ι : Type*} (s : Finset ι) (x : ι → E) :
    ⟪∑ i ∈ s, prod (x i) (x i), e⟫ = ∑ i ∈ s, ‖x i‖ ^ 2 := by
  simp only [sum_inner, h.inner_square_unit]

include h in
theorem sum_squares_eq_zero_iff {ι : Type*} (s : Finset ι) (x : ι → E) :
    ∑ i ∈ s, prod (x i) (x i) = 0 ↔ ∀ i ∈ s, x i = 0 := by
  constructor
  · intro he
    have ht := h.sum_squares_inner_unit s x
    rw [he, inner_zero_left, eq_comm, Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)] at ht
    simpa using ht
  · exact fun he => Finset.sum_eq_zero fun i hi => (h.square_eq_zero_iff _).mpr (he i hi)

/-- The cyclic sum of the three commutators vanishes, without the factor two. -/
theorem cyclic_commutator (x y z : E) :
    ⁅h.leftMul x, h.leftMul (prod y z)⁆ + ⁅h.leftMul y, h.leftMul (prod z x)⁆ +
      ⁅h.leftMul z, h.leftMul (prod x y)⁆ = 0 := by
  let : NonUnitalNonAssocCommRing E :=
    { (inferInstance : AddCommGroup E) with
      mul := prod
      mul_comm := h.comm
      mul_zero := h.zero_right
      zero_mul := h.zero_left
      left_distrib := h.add_right
      right_distrib := h.add_left }
  let : IsCommJordan E := ⟨h.jordan_identity⟩
  ext w
  rw [LinearMap.zero_apply]
  refine ((smul_eq_zero (r := (2 : ℝ))).mp ?_).resolve_left (by norm_num)
  rw [two_smul]
  have hp := congrArg (fun T : AddMonoid.End E => T w)
    (two_nsmul_lie_lmul_lmul_add_add_eq_zero x y z)
  rw [two_nsmul] at hp
  exact hp

end Optimlib.IsJordanProduct
