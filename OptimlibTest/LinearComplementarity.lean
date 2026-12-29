/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# P-matrix and linear complementarity checks

These examples separate uniqueness at one right-hand side from the P-matrix property,
and coordinate positivity from monotonicity in the Euclidean inner product.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.LinearComplementarity

local notation "L" => EuclideanSpace ℝ (Fin 1)
local notation "P" => EuclideanSpace ℝ (Fin 2)

/-- In dimension zero there are no nonempty principal minors or unit directions. -/
theorem empty_matrix (M : Matrix (Fin 0) (Fin 0) ℝ) (q : EuclideanSpace ℝ (Fin 0)) :
    IsPMatrix M ∧ M.det = 1 ∧ pMatrixAlpha M = 1 ∧ ∃! x, IsLCPSolution M q x := by
  refine ⟨(isPMatrix_iff M).mpr ?_, Matrix.det_isEmpty, by simp [pMatrixAlpha],
    0, ?_, fun _ _ => Subsingleton.elim _ _⟩
  · exact fun z hz => False.elim (hz (Subsingleton.elim _ _))
  · simp [isLCPSolution_iff]

/-- A genuinely mixed determinant. The empty minor alone contributes `1/3`. -/
theorem principal_minor_mixture :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; 1, 3]
    let d : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    pMatrixWeight d ∅ = 1 / 3 ∧ (∑ s, pMatrixWeight d s) = 1 ∧
      (∑ s, pMatrixWeight d s * (M.toBlock (· ∈ s) (· ∈ s)).det) = 8 / 3 := by
  intro M d
  refine ⟨?_, sum_pMatrixWeight d, ?_⟩
  · norm_num [pMatrixWeight, Fin.prod_univ_two, d]
  · rw [← det_diagonal_mix_eq_sum_principal, Matrix.det_fin_two]
    norm_num [M, d, Matrix.diagonal_mul, Matrix.diagonal_apply, Matrix.one_apply]

/-- The scalar sphere minimum recovers the entry, even when it is negative. -/
theorem scalar_alpha (a : ℝ) : pMatrixAlpha !![a] = a := by
  obtain ⟨z, hz, he⟩ := (isLeast_pMatrixAlpha !![a]).1
  have hsq := PiLp.norm_sq_eq_of_L2 _ z
  rw [mem_sphere_zero_iff_norm.mp hz, one_pow, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hsq
  rw [← he]
  norm_num [Finset.univ_unique, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]
  linear_combination -a * hsq

/-- The only nonempty principal minor of a scalar matrix is the entry. -/
theorem scalar_p_iff (a : ℝ) : IsPMatrix !![a] ↔ 0 < a := by
  constructor
  · intro h
    simpa [scalar_alpha] using h.alpha_pos
  · intro ha s hs
    obtain ⟨i, hi⟩ := hs
    rw [Matrix.det_eq_elem_of_subsingleton _ ⟨i, hi⟩]
    change 0 < (!![a] : Matrix (Fin 1) (Fin 1) ℝ) i i
    rw [Subsingleton.elim i 0]
    exact ha

/-- Extrapolating beyond the diagonal interval can destroy nonsingularity. -/
theorem extrapolation_singular :
    let M : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal ![-1]
    IsPMatrix M ∧ D 0 0 < 0 ∧ (1 - D + D * M).det = 0 := by
  norm_num [scalar_p_iff, Matrix.det_fin_one, Matrix.diagonal_mul]

/-- The upper triangular P-matrix in the two-coordinate example. -/
noncomputable def shear : Matrix (Fin 2) (Fin 2) ℝ := !![1, 3; 0, 1]

/-- Use the second coordinate when possible; otherwise the first is unchanged. -/
theorem shear_isPMatrix : IsPMatrix shear := by
  rw [isPMatrix_iff]
  intro z hz
  by_cases h : z 1 = 0
  · have h₀ : z 0 ≠ 0 := by
      intro he
      exact hz (PiLp.ext (by simp [Fin.forall_fin_two, h, he]))
    refine ⟨0, ?_⟩
    simp [shear, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      h, mul_self_pos, h₀]
  · refine ⟨1, ?_⟩
    simp [shear, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two,
      mul_self_pos, h]

theorem shear_all_rhs (q : P) : ∃! x, IsLCPSolution shear q x :=
  (isPMatrix_iff_forall_existsUnique_lcp shear).mp shear_isPMatrix q

/-- Even on the orthant the shear is not monotone, let alone strongly monotone. -/
theorem shear_not_monotone :
    ¬ ∀ x ∈ nonnegOrthant (Fin 2), ∀ y ∈ nonnegOrthant (Fin 2),
      0 ≤ ⟪shear.toEuclideanLin x - shear.toEuclideanLin y, x - y⟫ := by
  intro h
  have hn := h !₂[0, 1] (by norm_num [Fin.forall_fin_two]) !₂[1, 0]
    (by norm_num [Fin.forall_fin_two])
  norm_num [PiLp.inner_apply, Real.inner_apply, shear, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hn

/-- With `q=(-2,-1)`, the primal point `(0,1)` has slack `(1,0)` and is unique. -/
theorem shear_unique :
    IsLCPSolution shear !₂[-2, -1] !₂[0, 1] ∧
      ∀ x, IsLCPSolution shear !₂[-2, -1] x → x = !₂[0, 1] := by
  have hx : IsLCPSolution shear !₂[-2, -1] !₂[0, 1] := by
    norm_num [isLCPSolution_iff, shear, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.forall_fin_two]
  exact ⟨hx, fun _ hy => hy.unique hx shear_isPMatrix⟩

/-- Scalar `M=-1` has no solutions for negative input and only the two endpoint
candidates for nonnegative input. -/
theorem negative_scalar_iff (b : ℝ) (x : L) :
    IsLCPSolution !![-1] (!₂[b] : L) x ↔ 0 ≤ b ∧ (x = 0 ∨ x = !₂[b]) := by
  simp only [isLCPSolution_iff, PiLp.ext_iff, Fin.forall_fin_one]
  norm_num [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_eq_zero]
  grind

/-- Uniqueness at `q=0` does not imply the P-matrix property. -/
theorem negative_scalar_zero_unique :
    ¬ IsPMatrix !![(-1 : ℝ)] ∧ ∃! x, IsLCPSolution !![-1] (0 : L) x := by
  have h0 : (!₂[0] : L) = 0 := PiLp.ext (by simp)
  have h (x : L) : IsLCPSolution !![-1] 0 x ↔ x = 0 := by
    simpa [h0] using negative_scalar_iff 0 x
  exact ⟨by norm_num [scalar_p_iff], 0, (h 0).mpr rfl, fun x hx => (h x).mp hx⟩

/-- At `q=1` the two solutions are distinct. -/
theorem negative_scalar_one_two :
    (0 : L) ≠ !₂[1] ∧ ∀ x : L, IsLCPSolution !![-1] (!₂[1] : L) x ↔ x = 0 ∨ x = !₂[1] := by
  refine ⟨by norm_num [PiLp.ext_iff, Fin.forall_fin_one], fun x => ?_⟩
  simpa using negative_scalar_iff 1 x

/-- The sign-failure construction can have both nonzero positive and negative parts. -/
theorem mixed_sign_witness :
    let M : Matrix (Fin 2) (Fin 2) ℝ := -1
    IsLCPSolution M !₂[2, 3] !₂[2, 0] ∧ IsLCPSolution M !₂[2, 3] !₂[0, 3] := by
  intro M
  let z : P := !₂[2, -3]
  have h (i : Fin 2) : z i * M.toEuclideanLin z i ≤ 0 := by
    fin_cases i <;> norm_num [M, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply]
  have hp : z⁺ = !₂[2, 0] := by
    refine PiLp.ext fun i => ?_
    change (z i)⁺ = (!₂[2, 0] : P) i
    fin_cases i <;> norm_num [z, posPart_def]
  have hn : z⁻ = !₂[0, 3] := by
    refine PiLp.ext fun i => ?_
    change (z i)⁻ = (!₂[0, 3] : P) i
    fin_cases i <;> norm_num [z, negPart_def]
  have hq : (M.toEuclideanLin z)⁺ - M.toEuclideanLin (z⁺) = !₂[2, 3] := by
    rw [hp]
    refine PiLp.ext fun i => ?_
    change (M.toEuclideanLin z i)⁺ - M.toEuclideanLin !₂[2, 0] i = (!₂[2, 3] : P) i
    fin_cases i <;> norm_num [M, z, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply, posPart_def]
  rw [← hq, ← hp, ← hn]
  exact lcp_solutions_of_mul_nonpos h

/-- The coercivity bound also covers a strict negative product, not just LCP solutions. -/
theorem negative_product_bound :
    let M : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let x : L := !₂[1]
    let q : L := !₂[-6]
    ¬ IsLCPSolution M q x ∧ ‖x‖ ≤ ‖q‖ / pMatrixAlpha M := by
  intro M x q
  have hp : IsPMatrix M := (scalar_p_iff 2).mpr (by norm_num)
  refine ⟨?_, hp.norm_le_of_mul_nonpos ?_⟩ <;>
    norm_num [M, x, q, isLCPSolution_iff, Fin.forall_fin_one, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- The constant `1/α` is attained by two distinct positive scalar solutions. -/
theorem sensitivity_sharp :
    let M : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    let x : L := !₂[1]
    let y : L := !₂[3]
    let q : L := !₂[-2]
    let r : L := !₂[-6]
    IsLCPSolution M q x ∧ IsLCPSolution M r y ∧ ‖x - y‖ = ‖q - r‖ / pMatrixAlpha M := by
  intro M x y q r
  have hp : IsPMatrix M := (scalar_p_iff 2).mpr (by norm_num)
  have hx : IsLCPSolution M q x := by
    norm_num [M, x, q, isLCPSolution_iff, Fin.forall_fin_one, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have hy : IsLCPSolution M r y := by
    norm_num [M, y, r, isLCPSolution_iff, Fin.forall_fin_one, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine ⟨hx, hy, le_antisymm (hx.norm_sub_le hy hp) ?_⟩
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  norm_num [M, x, y, q, r, scalar_alpha, Real.norm_eq_abs]

end Optimlib.Examples.LinearComplementarity

#print axioms Optimlib.IsPMatrix
#print axioms Optimlib.pMatrixWeight
#print axioms Optimlib.det_diagonal_mix_eq_sum_principal
#print axioms Optimlib.sum_pMatrixWeight
#print axioms Optimlib.pMatrixWeight_nonneg
#print axioms Optimlib.IsPMatrix.det_diagonal_mix_pos
#print axioms Optimlib.isPMatrix_iff_det_diagonal_mix_ne_zero
#print axioms Optimlib.isPMatrix_iff
#print axioms Optimlib.pMatrixAlpha
#print axioms Optimlib.isLeast_pMatrixAlpha
#print axioms Optimlib.IsPMatrix.alpha_pos
#print axioms Optimlib.exists_pMatrixAlpha_le
#print axioms Optimlib.IsPMatrix.norm_le_of_mul_nonpos
#print axioms Optimlib.IsLCPSolution
#print axioms Optimlib.isLCPSolution_iff
#print axioms Optimlib.IsLCPSolution.mul_sub_nonpos
#print axioms Optimlib.IsLCPSolution.norm_sub_le
#print axioms Optimlib.IsLCPSolution.unique
#print axioms Optimlib.lcp_solutions_of_mul_nonpos
#print axioms Optimlib.exists_two_lcp_solutions_of_not_isPMatrix
#print axioms Optimlib.isPMatrix_iff_lcp_unique
#print axioms Optimlib.Examples.LinearComplementarity.empty_matrix
#print axioms Optimlib.Examples.LinearComplementarity.principal_minor_mixture
#print axioms Optimlib.Examples.LinearComplementarity.scalar_alpha
#print axioms Optimlib.Examples.LinearComplementarity.scalar_p_iff
#print axioms Optimlib.Examples.LinearComplementarity.extrapolation_singular
#print axioms Optimlib.Examples.LinearComplementarity.shear
#print axioms Optimlib.IsPMatrix.exists_lcp
#print axioms Optimlib.isPMatrix_iff_forall_existsUnique_lcp
#print axioms Optimlib.Examples.LinearComplementarity.shear_isPMatrix
#print axioms Optimlib.Examples.LinearComplementarity.shear_all_rhs
#print axioms Optimlib.Examples.LinearComplementarity.shear_not_monotone
#print axioms Optimlib.Examples.LinearComplementarity.shear_unique
#print axioms Optimlib.Examples.LinearComplementarity.negative_scalar_iff
#print axioms Optimlib.Examples.LinearComplementarity.negative_scalar_zero_unique
#print axioms Optimlib.Examples.LinearComplementarity.negative_scalar_one_two
#print axioms Optimlib.Examples.LinearComplementarity.mixed_sign_witness
#print axioms Optimlib.Examples.LinearComplementarity.negative_product_bound
#print axioms Optimlib.Examples.LinearComplementarity.sensitivity_sharp
