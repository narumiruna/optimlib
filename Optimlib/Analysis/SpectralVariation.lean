module

public import Optimlib.Analysis.SpectralMinor

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

open Module Matrix
open scoped RealInnerProductSpace

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

private theorem exists_comparison_vector (u v : Fin n → V) (k : Fin n) :
    ∃ x : V, x ≠ 0 ∧ (∀ i, k < i → ⟪u i, x⟫ = 0) ∧ ∀ i, i < k → ⟪v i, x⟫ = 0 := by
  let f : V →ₗ[ℝ] ({i // i ≠ k} → ℝ) := LinearMap.pi fun i =>
    innerₗ V (if k < i.val then u i.val else v i.val)
  have hdim : finrank ℝ ({i // i ≠ k} → ℝ) < finrank ℝ V := by
    rw [finrank_pi, finrank_euclideanSpace_fin]
    exact (Fintype.card_subtype_lt (x := k) (not_not.mpr rfl)).trans_eq (Fintype.card_fin _)
  obtain ⟨x, hx, hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim)
  have hz (i : Fin n) (hi : i ≠ k) : ⟪if k < i then u i else v i, x⟫ = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) ⟨i, hi⟩
  refine ⟨x, hx', fun i hi => ?_, fun i hi => ?_⟩
  · simpa [hi] using hz i hi.ne'
  · simpa [hi.not_gt] using hz i hi.ne

private theorem inner_sub_eq_sum {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef)
    (x : V) (t : ℝ) :
    ⟪toEuclideanLin A x, x⟫ - t * ‖x‖ ^ 2 =
      ∑ i, (spectrumDesc ha i - t) * ⟪frame ha i, x⟫ ^ 2 := by
  have hs := isSymmetric_toEuclideanLin_iff.mpr ha.isHermitian
  rw [← real_inner_self_eq_norm_sq, ← (frame ha).sum_inner_mul_inner x x,
    ← (frame ha).sum_inner_mul_inner (toEuclideanLin A x) x, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : toEuclideanLin A (frame ha i) = spectrumDesc ha i • frame ha i :=
    hs.apply_eigenvectorBasis finrank_euclideanSpace_fin i
  rw [hs, he, real_inner_smul_right, real_inner_comm (frame ha i) x,
    mul_assoc, ← sq, sub_mul]

open scoped Matrix.Norms.L2Operator in
/-- J. A. Tropp, Matrix Analysis (Caltech, 2022), Corollary 9.13 and Example 9.14. -/
theorem spectrumDesc_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef)
    (hb : B.PosSemidef) (k : Fin n) :
    spectrumDesc ha k ≤ spectrumDesc hb k + ‖A - B‖ := by
  obtain ⟨x, hx, hA, hB⟩ := exists_comparison_vector (frame ha) (frame hb) k
  have hl : spectrumDesc ha k * ‖x‖ ^ 2 ≤ ⟪toEuclideanLin A x, x⟫ := by
    rw [← sub_nonneg, inner_sub_eq_sum ha]
    refine Finset.sum_nonneg fun i _ => ?_
    rcases le_or_gt i k with hi | hi
    · exact mul_nonneg (sub_nonneg.mpr (spectrumDesc_antitone ha hi)) (sq_nonneg _)
    · simp [hA i hi]
  have hu : ⟪toEuclideanLin B x, x⟫ ≤ spectrumDesc hb k * ‖x‖ ^ 2 := by
    rw [← sub_nonpos, inner_sub_eq_sum hb]
    refine Finset.sum_nonpos fun i _ => ?_
    rcases le_or_gt k i with hi | hi
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (spectrumDesc_antitone hb hi))
        (sq_nonneg _)
    · simp [hB i hi]
  refine sub_le_iff_le_add'.mp (le_of_mul_le_mul_right ?_ (sq_pos_of_pos (norm_pos_iff.mpr hx)))
  rw [sub_mul]
  refine (sub_le_sub hl hu).trans ?_
  rw [← inner_sub_left, ← LinearMap.sub_apply, ← map_sub, sq, ← mul_assoc]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right ((A - B).l2_opNorm_mulVec x) (norm_nonneg _))

end Optimlib.SharedMeasurements
