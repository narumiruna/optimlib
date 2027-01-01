module

public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι : Type*} [Fintype ι]

private theorem sum_sq_row (P : Matrix ι ι ℤ) (i : ι) :
    ∑ j, P i j ^ 2 = (P * Pᵀ) i i := by
  simp only [Matrix.mul_apply, transpose_apply, sq]

private theorem abs_entry_le_of_mul_transpose {P : Matrix ι ι ℤ} {d : ℤ} (hd : 0 < d)
    (hP : P * Pᵀ = d • P) (i j : ι) : |P i j| ≤ d := by
  have hrow (k : ι) : P i k ^ 2 ≤ d * P i i := by
    calc
      P i k ^ 2 ≤ ∑ l, P i l ^ 2 :=
        Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ k)
      _ = d * P i i := by rw [sum_sq_row, hP, Matrix.smul_apply, smul_eq_mul]
  have hii : P i i ≤ d := by
    by_contra! h
    exact (mul_lt_mul_of_pos_right h (hd.trans h)).not_ge (by simpa [sq] using hrow i)
  rw [← abs_of_pos hd, ← sq_le_sq, sq d]
  exact (hrow j).trans (mul_le_mul_of_nonneg_left hii hd.le)

private theorem IsRational.exists_scaled_projector {κ : Type*} [Fintype κ] [DecidableEq κ]
    {E : Submodule ℝ (ι → ℝ)} (h : IsRational E) (b : Basis κ ℤ (integerLattice E)) :
    ∃ P : Matrix ι ι ℤ, (P.map (Int.castRingHom ℝ)).mulVecLin.range = E ∧
      P * Pᵀ = gramDet b • P := by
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
    rw [hsym]
    change P * (Q * _) = _
    rw [← Matrix.mul_assoc, hPQ, Matrix.smul_mul]

private theorem IsRational.exists_bounded_matrix {E : Submodule ℝ (ι → ℝ)} (h : IsRational E) :
    ∃ P : Matrix ι ι ℤ, (P.map (Int.castRingHom ℝ)).mulVecLin.range = E ∧
      ∀ i j, |(P i j : ℝ)| ≤ height E ^ 2 := by
  let b := finBasis ℤ (integerLattice E)
  obtain ⟨P, hrange, hP⟩ := h.exists_scaled_projector b
  refine ⟨P, hrange, fun i j => ?_⟩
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

private theorem diagonal_of_mul_transpose_eq_self [DecidableEq ι] {P : Matrix ι ι ℤ}
    (hP : P * Pᵀ = P) :
    ∃ S : Finset ι, P = diagonal (fun i => if i ∈ S then 1 else 0) := by
  refine ⟨Finset.univ.filter (fun i => P i i = 1), ?_⟩
  ext i j
  have hrow : ∑ k, P i k ^ 2 = P i i := by rw [sum_sq_row, hP]
  by_cases hij : i = j
  · subst j
    have hle : P i i ^ 2 ≤ ∑ k, P i k ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hsq := (hle.trans_eq hrow).antisymm (Int.le_self_sq _)
    rcases eq_zero_or_one_of_sq_eq_self hsq with hi | hi <;> simp [hi]
  · rw [diagonal_apply_ne _ hij]
    by_contra h
    have hlt : P i i ^ 2 < ∑ k, P i k ^ 2 :=
      Finset.single_lt_sum (f := fun k => P i k ^ 2) (Ne.symm hij)
        (Finset.mem_univ i) (Finset.mem_univ j) (sq_pos_of_ne_zero h) fun _ _ _ => sq_nonneg _
    exact (Int.le_self_sq _).not_gt (hlt.trans_eq hrow)

theorem IsRational.exists_coordinate_of_height_lt_sqrt_two {E : Submodule ℝ (ι → ℝ)}
    (h : IsRational E) (hE : height E < Real.sqrt 2) : ∃ S : Finset ι, E = coordinate S := by
  classical
  let b := finBasis ℤ (integerLattice E)
  have hpos := gramDet_pos b
  rw [height_eq b, Real.sqrt_lt_sqrt_iff (by exact_mod_cast hpos.le)] at hE
  have hlt : gramDet b < 2 := by exact_mod_cast hE
  have hd : gramDet b = 1 := by omega
  obtain ⟨P, hrange, hP⟩ := h.exists_scaled_projector b
  rw [hd, one_smul] at hP
  obtain ⟨S, rfl⟩ := diagonal_of_mul_transpose_eq_self hP
  refine ⟨S, ?_⟩
  rw [← hrange, diagonal_map (map_zero _)]
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩ i hi
    simp [mulVec_diagonal, hi]
  · intro x hx
    refine ⟨x, ?_⟩
    ext i
    by_cases hi : i ∈ S <;> simp [mulVec_diagonal, hi, hx i]

theorem IsRational.height_eq_one_iff {E : Submodule ℝ (ι → ℝ)} (h : IsRational E) :
    height E = 1 ↔ ∃ S : Finset ι, E = coordinate S := by
  constructor
  · intro hE
    apply h.exists_coordinate_of_height_lt_sqrt_two
    rw [hE, Real.lt_sqrt zero_le_one, one_pow]
    exact one_lt_two
  · rintro ⟨S, rfl⟩
    exact height_coordinate S

theorem encard_height_eq_choose (s : ℕ) {D : ℝ} (hD : 1 ≤ D) (hD' : D < Real.sqrt 2) :
    {E : Submodule ℝ (ι → ℝ) | finrank ℝ E = s ∧ IsRational E ∧ height E ≤ D}.encard =
      ↑((Fintype.card ι).choose s) := by
  classical
  refine le_antisymm ?_ (choose_le_encard s hD)
  rw [← Fintype.card_finset_len, ← ENat.card_eq_coe_fintype_card, ← Set.encard_ofPred]
  refine le_trans (Set.encard_le_encard ?_) (Set.encard_image_le coordinate _)
  rintro E ⟨hr, hE, h⟩
  obtain ⟨S, rfl⟩ := hE.exists_coordinate_of_height_lt_sqrt_two (h.trans_lt hD')
  exact ⟨S, (finrank_coordinate S).symm.trans hr, rfl⟩

end Optimlib.RationalSubspace
