module

public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι : Type*} [Fintype ι]

private theorem abs_entry_le_of_mul_transpose {P : Matrix ι ι ℤ} {d : ℤ} (hd : 0 < d)
    (hP : P * Pᵀ = d • P) (i j : ι) : |P i j| ≤ d := by
  have hrow (k : ι) : P i k ^ 2 ≤ d * P i i := by
    calc
      P i k ^ 2 ≤ ∑ l, P i l ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ = (P * Pᵀ) i i := by simp only [Matrix.mul_apply, transpose_apply, sq]
      _ = d * P i i := by rw [hP, Matrix.smul_apply, smul_eq_mul]
  have hii : P i i ≤ d := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right h (hd.trans h)).not_ge (by simpa [sq] using hrow i)
  rw [← abs_of_pos hd, ← sq_le_sq, sq d]
  exact (hrow j).trans (mul_le_mul_of_nonneg_left hii hd.le)

private theorem IsRational.exists_bounded_matrix {E : Submodule ℝ (ι → ℝ)} (h : IsRational E) :
    ∃ P : Matrix ι ι ℤ, (P.map (Int.castRingHom ℝ)).mulVecLin.range = E ∧
      ∀ i j, |(P i j : ℝ)| ≤ height E ^ 2 := by
  let b := finBasis ℤ (integerLattice E)
  let Q := basisMatrix b
  let P := Q * ((Qᵀ * Q).adjugate * Qᵀ)
  have hPQ : P * Q = gramDet b • Q := by
    unfold P
    rw [Matrix.mul_assoc, Matrix.mul_assoc, adjugate_mul, Matrix.mul_smul, Matrix.mul_one]
    rfl
  refine ⟨P, ?_, ?_⟩
  · have hQ : (Q.map (Int.castRingHom ℝ)).mulVecLin.range = E := by
      rw [range_mulVecLin]
      exact h.span_basis b
    rw [← hQ]
    apply le_antisymm
    · unfold P
      rw [Matrix.map_mul, Matrix.mulVecLin_mul]
      exact LinearMap.range_comp_le_range _ _
    · rw [range_mulVecLin]
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      have hd : (gramDet b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (gramDet_pos b).ne'
      apply (Submodule.smul_mem_iff _ hd).mp
      refine ⟨(Q.map (Int.castRingHom ℝ)).col j, ?_⟩
      rw [mulVecLin_apply, ← col_mul_eq_mulVec_col, ← Matrix.map_mul, hPQ]
      ext i
      simp
  · have hsym : Pᵀ = P := by
      unfold P
      rw [transpose_mul, transpose_mul, transpose_transpose,
        (isSymm_transpose_mul_self Q).adjugate.eq, Matrix.mul_assoc]
    have hP : P * Pᵀ = gramDet b • P := by
      rw [hsym]
      change P * (Q * _) = _
      rw [← Matrix.mul_assoc, hPQ, Matrix.smul_mul]
    intro i j
    rw [height_sq b, ← Int.cast_abs]
    exact_mod_cast abs_entry_le_of_mul_transpose (gramDet_pos b) hP i j

theorem finite_height_le (D : ℝ) :
    {E : Submodule ℝ (ι → ℝ) | IsRational E ∧ height E ≤ D}.Finite := by
  let N := ⌊D ^ 2⌋
  let f := fun P : Matrix ι ι (Set.Icc (-N) N) =>
    (P.map fun z => (z.val : ℝ)).mulVecLin.range
  apply (Set.finite_range f).subset
  rintro E ⟨hE, hD⟩
  obtain ⟨P, hP, hbound⟩ := hE.exists_bounded_matrix
  have hmem (i j : ι) : P i j ∈ Set.Icc (-N) N := by
    apply abs_le.mp
    rw [Int.le_floor, Int.cast_abs]
    exact (hbound i j).trans (pow_le_pow_left₀ (zero_le_one.trans (one_le_height E)) hD 2)
  exact ⟨of fun i j => ⟨P i j, hmem i j⟩, hP⟩

end Optimlib.RationalSubspace
