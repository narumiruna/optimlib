/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Jordan squares on coordinate pairs and in dimension zero
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.SymmetricCone

local notation "V" => WithLp 2 (ℝ × ℝ)

/-- Here the two real coordinates multiply separately, not by the Lorentz product. -/
noncomputable def pairProduct (x y : V) : V :=
  WithLp.toLp 2 (x.fst * y.fst, x.snd * y.snd)

theorem pairJordan : IsJordanProduct pairProduct (WithLp.toLp 2 (1, 1)) where
  add_left _ _ _ := by simp [pairProduct, WithLp.ext_iff, add_mul]
  smul_left _ _ _ := by simp [pairProduct, WithLp.ext_iff, mul_assoc]
  comm _ _ := by simp [pairProduct, mul_comm]
  unit_right _ := by simp [pairProduct, WithLp.ext_iff, Prod.ext_iff]
  jordan_identity _ _ := by simp [pairProduct, mul_assoc]
  inner _ _ _ := by
    simp only [pairProduct, WithLp.prod_inner_apply, WithLp.fst, WithLp.snd,
      Real.inner_apply, mul_assoc]

noncomputable def axis (i : Bool) : V :=
  if i then WithLp.toLp 2 (1, 0) else WithLp.toLp 2 (0, 1)

theorem axes : pairJordan.SpectralIdempotents axis := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    cases i <;> simp [axis, WithLp.ext_iff, Prod.ext_iff]
  · intro i
    cases i <;> simp [axis, pairProduct]
  · intro i j hij
    cases i <;> cases j <;> simp_all [axis, pairProduct, WithLp.ext_iff, Prod.ext_iff]
  · simp [axis, WithLp.ext_iff]

theorem expand (s t : ℝ) :
    WithLp.toLp 2 (s, t) = ∑ i : Bool, (if i then s else t) • axis i := by
  simp [axis, WithLp.ext_iff]

/-- A strictly positive spectrum has a square root in the same coordinates. -/
theorem interior_and_root :
    let x : V := WithLp.toLp 2 (4, 9)
    x ∈ interior (pairJordan.squareCone : Set V) ∧
      pairJordan.spectralMap Real.sqrt x = WithLp.toLp 2 (2, 3) ∧
      pairProduct (pairJordan.spectralMap Real.sqrt x) (pairJordan.spectralMap Real.sqrt x) = x := by
  intro x
  have hx : x ∈ interior (pairJordan.squareCone : Set V) := by
    rw [pairJordan.mem_interior_squareCone_iff_pos axes (expand 4 9)]
    norm_num [Bool.forall_bool]
  refine ⟨hx, ?_, pairJordan.spectralMap_sqrt_sq (interior_subset hx)⟩
  rw [pairJordan.spectralMap_eq_sum Real.sqrt axes (expand 4 9), expand 2 3]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  cases i <;> apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr <;> norm_num

/-- A zero spectral coefficient permits positivity but excludes every negative shift
along its idempotent, however small. -/
theorem singular_boundary :
    let x : V := WithLp.toLp 2 (4, 0)
    (pairJordan.leftMul x).IsPositive ∧ x ∉ interior (pairJordan.squareCone : Set V) ∧
      ∀ t : ℝ, 0 < t → x - t • axis false ∉ pairJordan.squareCone := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · rw [← pairJordan.mem_squareCone_iff_isPositive,
      pairJordan.mem_squareCone_iff_nonneg axes (expand 4 0)]
    norm_num [Bool.forall_bool]
  · rw [pairJordan.mem_interior_squareCone_iff_pos axes (expand 4 0)]
    norm_num [Bool.forall_bool]
  · intro t ht hm
    have hh := pairJordan.mem_squareCone_iff_inner_nonneg.mp hm (axis false)
    simp [x, axis, pairProduct, WithLp.prod_inner_apply] at hh
    exact ht.not_ge hh

/-- The two nonzero projected parts form a complementary pair, with the dual part subtracted. -/
theorem mixed_projection :
    let x : V := WithLp.toLp 2 (4, 0)
    let y : V := WithLp.toLp 2 (0, 2)
    coneProjection pairJordan.squareCone (x - y) = x ∧
      x ∈ pairJordan.squareCone ∧ y ∈ pairJordan.squareCone ∧ pairProduct x y = 0 := by
  intro x y
  have hz : x - y = WithLp.toLp 2 ((4 : ℝ), (-2 : ℝ)) := by
    norm_num [x, y, WithLp.ext_iff, Prod.ext_iff]
  have hp : coneProjection pairJordan.squareCone (x - y) = x := by
    rw [hz, pairJordan.coneProjection_squareCone_eq_sum axes (expand 4 (-2))]
    refine Eq.trans ?_ (expand 4 0).symm
    refine Finset.sum_congr rfl fun i _ => ?_
    cases i <;> norm_num
  exact ⟨hp, (pairJordan.coneProjection_squareCone_sub_eq_iff x y).mp hp⟩

/-- Without feasibility, cancellation in the scalar pairing does not force a zero product. -/
theorem orthogonal_not_complementary :
    let x : V := WithLp.toLp 2 (1, -1)
    let y : V := WithLp.toLp 2 (1, 1)
    ⟪x, y⟫ = 0 ∧ pairProduct x y ≠ 0 ∧ x ∉ pairJordan.squareCone ∧
      ¬ (pairJordan.leftMul x).IsPositive ∧ y ∈ pairJordan.squareCone := by
  intro x y
  have hx : x ∉ pairJordan.squareCone := by
    rw [pairJordan.mem_squareCone_iff_nonneg axes (expand 1 (-1))]
    norm_num [Bool.forall_bool]
  refine ⟨?_, ?_, hx, mt pairJordan.mem_squareCone_iff_isPositive.mpr hx,
    interior_subset pairJordan.unit_mem_interior_squareCone⟩
  · norm_num [x, y, WithLp.prod_inner_apply, Real.inner_apply]
  · norm_num [x, y, pairProduct, WithLp.ext_iff, Prod.ext_iff]

local notation "Z" => SymmetricMatrix (Fin 0)
local notation "J" => SymmetricMatrix.jordanProduct_isJordanProduct (Fin 0)

/-- The zero-by-zero matrix has no spectral coefficients. It is interior and projects to itself. -/
theorem empty_spectrum :
    (0 : Z) ∈ interior ((J).squareCone : Set Z) ∧ coneProjection (J).squareCone 0 = 0 := by
  have hc : (J).SpectralIdempotents (fun _ : Fin 0 => (0 : Z)) := by
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, ?_⟩
    ext i j
    exact Fin.elim0 i
  have hx : (0 : Z) = ∑ _ : Fin 0, (0 : ℝ) • (0 : Z) := by simp
  rw [(J).mem_interior_squareCone_iff_pos hc hx, (J).coneProjection_squareCone_eq_sum hc hx]
  simp

end Optimlib.Examples.SymmetricCone

#print axioms Optimlib.IsJordanProduct.inner_idempotent_square
#print axioms Optimlib.IsJordanProduct.leftMul_isPositive_of_idempotent
#print axioms Optimlib.IsJordanProduct.mem_peirce_zero_of_inner_square_eq_zero
#print axioms Optimlib.IsJordanProduct.squareCone
#print axioms Optimlib.IsJordanProduct.mem_squareCone_iff_inner_nonneg
#print axioms Optimlib.IsJordanProduct.mem_squareCone_iff_isPositive
#print axioms Optimlib.IsJordanProduct.mem_squareCone_iff_nonneg
#print axioms Optimlib.IsJordanProduct.square_mem_squareCone
#print axioms Optimlib.IsJordanProduct.spectralMap_sqrt_sq
#print axioms Optimlib.IsJordanProduct.mem_squareCone
#print axioms Optimlib.IsJordanProduct.coe_squareCone
#print axioms Optimlib.IsJordanProduct.range_square_eq_setOf_isPositive
#print axioms Optimlib.IsJordanProduct.setOf_isPositive_eq_setOf_inner_nonneg
#print axioms Optimlib.IsJordanProduct.innerDual_squareCone
#print axioms Optimlib.IsJordanProduct.inner_nonneg_of_mem_squareCone
#print axioms Optimlib.IsJordanProduct.isClosed_squareCone
#print axioms Optimlib.IsJordanProduct.convex_squareCone
#print axioms Optimlib.IsJordanProduct.salient_squareCone
#print axioms Optimlib.IsJordanProduct.inner_pos_of_mem_interior_squareCone
#print axioms Optimlib.IsJordanProduct.sub_smul_unit_mem_squareCone_iff
#print axioms Optimlib.IsJordanProduct.mem_interior_squareCone_iff_bound
#print axioms Optimlib.IsJordanProduct.unit_mem_interior_squareCone
#print axioms Optimlib.IsJordanProduct.mem_interior_squareCone_iff_pos
#print axioms Optimlib.IsJordanProduct.coneProjection_squareCone_eq_sum
#print axioms Optimlib.IsJordanProduct.coneProjection_squareCone
#print axioms Optimlib.IsJordanProduct.idempotent_spectralMap_pos
#print axioms Optimlib.IsJordanProduct.prod_spectralMap_pos_eq_self
#print axioms Optimlib.IsJordanProduct.mem_peirce_zero_spectralMap_pos
#print axioms Optimlib.IsJordanProduct.inner_eq_zero_iff_prod_eq_zero
#print axioms Optimlib.IsJordanProduct.coneProjection_squareCone_sub_eq_iff
#print axioms Optimlib.Examples.SymmetricCone.pairProduct
#print axioms Optimlib.Examples.SymmetricCone.pairJordan
#print axioms Optimlib.Examples.SymmetricCone.axis
#print axioms Optimlib.Examples.SymmetricCone.axes
#print axioms Optimlib.Examples.SymmetricCone.expand
#print axioms Optimlib.Examples.SymmetricCone.interior_and_root
#print axioms Optimlib.Examples.SymmetricCone.singular_boundary
#print axioms Optimlib.Examples.SymmetricCone.mixed_projection
#print axioms Optimlib.Examples.SymmetricCone.orthogonal_not_complementary
#print axioms Optimlib.Examples.SymmetricCone.empty_spectrum
