module

public import Optimlib.Analysis.RationalSubspace
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Optimlib.Analysis.LabelMinor

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module Matrix

/-- Tang and Lim, arXiv:2612.27844, Lemma 12, p. 19. -/
theorem exists_height_pivot {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Submodule ℝ (ι → ℝ)} (b : Basis κ ℤ (integerLattice E)) :
    ∃ p : κ → ι, (Matrix.of fun i j => (b i).val (p j)).det ≠ 0 ∧
      height E ≤ (Fintype.card ι : ℝ) ^ Fintype.card κ *
        |((Matrix.of fun i j => (b i).val (p j)).det : ℝ)| := by
  obtain ⟨p, hp, h⟩ := exists_label_minor b
  refine ⟨p, hp, ?_⟩
  unfold IsLabel at h
  choose t ht hq using h
  let Q := (basisMatrix b).map (Int.castRingHom ℝ)
  let M := Q.submatrix p id
  let T := Matrix.of t
  have hQ : Q = T * M := by
    ext i j
    exact hq i j
  have hT (i j : κ) : |(Tᵀ * T) i j| ≤ (Fintype.card ι : ℝ) := by
    rw [Matrix.mul_apply, ← mul_one (Fintype.card ι : ℝ), ← nsmul_eq_mul, ← Finset.card_univ]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht k i)).trans (ht k j)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [← Int.coe_castRingHom, RingHom.map_det, ← det_transpose, height_sq b, cast_gramDet,
    mul_pow, sq_abs]
  change (Qᵀ * Q).det ≤ _ * M.det ^ 2
  rw [hQ, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Tᵀ, det_mul, det_transpose,
    det_mul, mul_left_comm, ← sq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine (le_abs_self _).trans ((Matrix.det_le (abv := AbsoluteValue.abs) hT).trans ?_)
  rw [nsmul_eq_mul, sq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hcard : Fintype.card κ ≤ Fintype.card ι := by
    simpa only [finrank_pi] using (basis_linearIndependent b).fintype_card_le_finrank
  exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hcard _)

end Optimlib.RationalSubspace
