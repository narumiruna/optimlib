/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Faraut and Korányi, Analysis on Symmetric Cones (1994), Chapters I–IV

Our example uses Jordan frames to solve the nearest-point problem of
Boyd and Vandenberghe (2004), §8.1.1. The two cones have the same spectral
coefficients here, but the matrix embedding doubles the squared distance.
-/

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace

namespace Optimlib.FarautKoranyi1994

open SymmetricMatrix

local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "z₀" => vec (1, 3)
local notation "x₀" => vec (2, 2)
local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "J" => jordanProduct_isJordanProduct (Fin 2)

/-- Put the scalar in both diagonal entries and the spatial coordinate off diagonal. -/
def slice (u : V) : S :=
  ofMatrix !![u.fst, u.snd; u.snd, u.fst] (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp)

/-- The underlying constant-diagonal matrix. -/
theorem toMatrix_slice (u : V) : (slice u).toMatrix = !![u.fst, u.snd; u.snd, u.fst] := rfl

/-- The indefinite input. -/
def Z : S := slice z₀

/-- The candidate nearest PSD matrix. -/
def X : S := slice x₀

/-- The input and solution in matrix coordinates. -/
theorem data : Z.toMatrix = !![1, 3; 3, 1] ∧ X.toMatrix = !![2, 2; 2, 2] := ⟨rfl, rfl⟩

/-- Each coordinate difference occurs twice in the Frobenius norm squared. -/
theorem norm_scale (u v : V) : ‖slice v - slice u‖ ^ 2 = 2 * ‖v - u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_trace, WithLp.prod_norm_sq_eq_of_L2]
  simp [toMatrix_slice, Matrix.trace_fin_two, Real.norm_eq_abs]
  ring

local notation "r" => (√2)⁻¹

private theorem inv_sqrt_two_mul_self : r * r = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]

/-- The normalized directions `(1,1)` and `(1,-1)`, as columns. -/
def U : Matrix.unitaryGroup (Fin 2) ℝ :=
  ⟨!![r, r; r, -r], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.one_apply, mul_neg, neg_mul, inv_sqrt_two_mul_self]⟩

/-- A weighted sum of the two rank-one projectors has a constant diagonal. -/
theorem projector_sum (a : Fin 2 → ℝ) :
    (∑ i, a i • columnProjector U i) = slice (vec ((a 0 + a 1) / 2, (a 0 - a 1) / 2)) := by
  rw [Fin.sum_univ_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [toMatrix_slice, columnProjector_apply, U, mul_neg, neg_mul, inv_sqrt_two_mul_self] <;> ring

/-- The eigenvalues on the sum and difference directions are `4` and `-2`. -/
theorem psd_decomposition :
    Z = ∑ i, ![(4 : ℝ), -2] i • columnProjector U i := by
  rw [projector_sum]
  norm_num [Z]

/-- The normalized column projectors give the full Jordan spectrum. -/
theorem psd_spectrum : (J).jordanSpectrum Z = {4, -2} := by
  rw [(columnProjector_jordanFrame U).jordanSpectrum_eq psd_decomposition, Fin.univ_val_map]
  rfl

/-- Positive entries do not suffice for positive semidefiniteness. -/
theorem input_not_psd : Z ∉ K := by
  rw [← squareCone_eq_positiveSemidefiniteCone, (J).mem_squareCone_iff_nonneg
    (columnProjector_jordanFrame U).toSpectralIdempotents psd_decomposition]
  intro h
  specialize h 1
  norm_num at h

/-- Truncating the negative coefficient projects onto the full PSD cone. -/
theorem psd_projection : coneProjection K Z = X := by
  rw [← squareCone_eq_positiveSemidefiniteCone, (J).coneProjection_squareCone_eq_sum
    (columnProjector_jordanFrame U).toSpectralIdempotents psd_decomposition, projector_sum]
  norm_num [X]

/-- The all-twos matrix is the unique nearest PSD matrix, not just the nearest on the slice. -/
theorem psd_unique : minimizers (halfSquaredDist Z) (K : Set S) = {X} := by
  ext p
  rw [mem_minimizers_iff_coneProjection, psd_projection, Set.mem_singleton_iff, eq_comm]

/-- The positive-dual slack is PSD and annihilates the solution. -/
theorem complementary :
    X ∈ K ∧ X - Z ∈ K ∧ ⟪X, X - Z⟫ = 0 ∧ X.toMatrix * (X - Z).toMatrix = 0 := by
  have h : coneProjection (J).squareCone (X - (X - Z)) = X := by
    rw [sub_sub_cancel, squareCone_eq_positiveSemidefiniteCone, psd_projection]
  rw [IsJordanProduct.coneProjection_squareCone_sub_eq_iff, squareCone_eq_positiveSemidefiniteCone]
    at h
  obtain ⟨hx, hy, hp⟩ := h
  have hm := (jordanProduct_eq_zero_iff_mul_eq_zero hx hy).mp hp
  exact ⟨hx, hy, (inner_eq_zero_iff_mul_eq_zero hx hy).mpr hm, hm⟩

/-- Reversing the subtraction would give an infeasible slack. -/
theorem wrong_sign : Z - X ∉ K := by
  intro h
  exact input_not_psd (by simpa using add_mem h complementary.1)

/-- The Lorentz frame has the same two coefficients; truncation gives `(2,2)`. -/
theorem soc_projection : coneProjection (secondOrderCone ℝ) z₀ = x₀ := by
  have h : z₀ = ∑ i : Bool, (if i then (-2 : ℝ) else 4) •
      (if i then socFrameMin (1 : ℝ) else socFrameMax (1 : ℝ)) := by
    norm_num [Fintype.sum_bool, socFrameMin, socFrameMax, WithLp.ext_iff, Prod.ext_iff]
  rw [← soc_squareCone, (socJordanProduct_isJordanProduct ℝ).coneProjection_squareCone_eq_sum
    (soc_jordanFrame (norm_one (α := ℝ))).toSpectralIdempotents h]
  norm_num [Fintype.sum_bool, socFrameMax, WithLp.ext_iff, Prod.ext_iff]

/-- The two-dimensional Lorentz problem also has a unique minimizer. -/
theorem soc_unique :
    minimizers (halfSquaredDist z₀) (secondOrderCone ℝ : Set V) = {x₀} := by
  ext p
  rw [mem_minimizers_iff_coneProjection, soc_projection, Set.mem_singleton_iff, eq_comm]

/-- The Frobenius distance is `2`, whereas the Euclidean distance is `√2`. -/
theorem residual_norms : ‖X - Z‖ = 2 ∧ ‖x₀ - z₀‖ = √2 := by
  have h : ‖x₀ - z₀‖ ^ 2 = 2 := by norm_num [WithLp.prod_norm_sq_eq_of_L2]
  constructor
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp
    rw [X, Z, norm_scale, h, sq]
  · exact ((Real.sqrt_eq_iff_eq_sq zero_le_two (norm_nonneg _)).mpr h.symm).symm

/-- The two optimal half-squared distances differ by the factor of two above. -/
theorem costs : halfSquaredDist Z X = 2 ∧ halfSquaredDist z₀ x₀ = 1 := by
  norm_num [halfSquaredDist, residual_norms.1, residual_norms.2, Real.sq_sqrt]

end Optimlib.FarautKoranyi1994

#print axioms Optimlib.FarautKoranyi1994.slice
#print axioms Optimlib.FarautKoranyi1994.toMatrix_slice
#print axioms Optimlib.FarautKoranyi1994.Z
#print axioms Optimlib.FarautKoranyi1994.X
#print axioms Optimlib.FarautKoranyi1994.data
#print axioms Optimlib.FarautKoranyi1994.norm_scale
#print axioms Optimlib.FarautKoranyi1994.inv_sqrt_two_mul_self
#print axioms Optimlib.FarautKoranyi1994.U
#print axioms Optimlib.FarautKoranyi1994.projector_sum
#print axioms Optimlib.FarautKoranyi1994.psd_decomposition
#print axioms Optimlib.FarautKoranyi1994.psd_spectrum
#print axioms Optimlib.FarautKoranyi1994.input_not_psd
#print axioms Optimlib.FarautKoranyi1994.psd_projection
#print axioms Optimlib.FarautKoranyi1994.psd_unique
#print axioms Optimlib.FarautKoranyi1994.complementary
#print axioms Optimlib.FarautKoranyi1994.wrong_sign
#print axioms Optimlib.FarautKoranyi1994.soc_projection
#print axioms Optimlib.FarautKoranyi1994.soc_unique
#print axioms Optimlib.FarautKoranyi1994.residual_norms
#print axioms Optimlib.FarautKoranyi1994.costs
