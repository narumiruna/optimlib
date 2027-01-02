module

public import Optimlib.Analysis.MeasurementFlags
public import Mathlib.Analysis.Matrix.PosDef
import Optimlib.Analysis.WeightedMinor

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.SharedMeasurements

open Module Finset Matrix
open scoped Matrix.Norms.L2Operator

variable {n j : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

variable {B : Matrix (Fin n) (Fin n) ℝ}

def spectrumDesc (hB : B.PosSemidef) : Fin n → ℝ :=
  (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvalues finrank_euclideanSpace_fin

def frame (hB : B.PosSemidef) : OrthonormalBasis (Fin n) ℝ V :=
  (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).eigenvectorBasis finrank_euclideanSpace_fin

theorem spectrumDesc_antitone (hB : B.PosSemidef) : Antitone (spectrumDesc hB) :=
  LinearMap.IsSymmetric.eigenvalues_antitone _ _

private def axes (hB : B.PosSemidef) : unitaryGroup (Fin n) ℝ :=
  ⟨(EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix (frame hB),
    (EuclideanSpace.basisFun (Fin n) ℝ).toMatrix_orthonormalBasis_mem_unitary _⟩

private theorem mul_axes (hB : B.PosSemidef) :
    B * (axes hB : Sq) = (axes hB : Sq) * diagonal (spectrumDesc hB) := by
  ext i k
  rw [Matrix.mul_diagonal, mul_comm]
  have h := (isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian).apply_eigenvectorBasis
    finrank_euclideanSpace_fin k
  simpa only [toLpLin_apply, PiLp.smul_apply, smul_eq_mul] using!
    congrArg (fun v : V => v i) h

theorem spectrumDesc_nonneg (hB : B.PosSemidef) (k : Fin n) : 0 ≤ spectrumDesc hB k := by
  have h := hB.conjTranspose_mul_mul_same (axes hB : Sq)
  rw [Matrix.mul_assoc, mul_axes, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose,
    Unitary.coe_star_mul_self, Matrix.one_mul] at h
  simpa using h.diag_nonneg (i := k)

private def coords (hB : B.PosSemidef) (M : Sq) : Sq :=
  (axes hB : Sq)ᵀ * M

private theorem coords_entry (hB : B.PosSemidef) {M : Sq} (hm : ‖M‖ ≤ (n : ℝ) ^ 2)
    (i k : Fin n) : |coords hB M i k| ≤ (n : ℝ) ^ 2 := by
  have ht : ‖coords hB M‖ ≤ (n : ℝ) ^ 2 := by
    unfold coords
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
    exact hm
  exact (Matrix.norm_le_iff (sq_nonneg _)).mp ((Matrix.norm_le_l2_opNorm _).trans ht) i k

private theorem submatrix_eq (hB : B.PosSemidef) (M : Sq) (r c : Fin j → Fin n) :
    (Mᵀ * B * M).submatrix r c =
    ((coords hB M).submatrix id r)ᵀ * diagonal (spectrumDesc hB) * (coords hB M).submatrix id c := by
  have hu : (axes hB : Sq) * (axes hB : Sq)ᵀ = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact Unitary.coe_mul_star_self _
  have he : Mᵀ * B * M = (coords hB M)ᵀ * diagonal (spectrumDesc hB) * coords hB M := by
    unfold coords
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc Mᵀ (axes hB : Sq), ← mul_axes,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (axes hB : Sq), hu,
      Matrix.one_mul]
  rw [he, Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, transpose_submatrix, submatrix_id_id]

structure MinorBounds (hB : B.PosSemidef) (M : Sq) : Prop where
  leading : ∀ (j : ℕ) (hj : j ≤ n),
    ((n : ℝ) ^ (16*j))⁻¹ * ∏ i, spectrumDesc hB (Fin.castLE hj i) ≤
      ((Mᵀ * B * M).submatrix (Fin.castLE hj) (Fin.castLE hj)).det
  minor : ∀ (j : ℕ) (hj : j ≤ n) (r c : Fin j → Fin n),
    |((Mᵀ * B * M).submatrix r c).det| ≤ (n : ℝ) ^ (6*j) * ∏ i, spectrumDesc hB (Fin.castLE hj i)

theorem minorBounds_of_projected (hB : B.PosSemidef) {M : Sq} (hm : ‖M‖ ≤ (n : ℝ) ^ 2)
    (hd : ∀ (j : ℕ) (hj : j ≤ n),
      ((n : ℝ) ^ (8*j))⁻¹ ≤ |(projected M hj (frame hB ∘ Fin.castLE hj)).det|) :
    MinorBounds hB M := by
  constructor
  · intro j hj
    rw [submatrix_eq hB, mul_comm]
    refine le_trans ?_ (leading_minor_le _ (spectrumDesc_nonneg hB) hj)
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun _ _ => spectrumDesc_nonneg hB _)
    have h := pow_le_pow_left₀ (by positivity) (hd j hj) 2
    rw [inv_pow, ← pow_mul, show 8 * j * 2 = 16 * j by omega, sq_abs] at h
    exact h
  · intro j hj r c
    rw [submatrix_eq hB]
    exact abs_det_weighted_le (spectrumDesc_nonneg hB) (spectrumDesc_antitone hB) hj
      (fun i k => coords_entry hB hm i (r k)) (fun i k => coords_entry hB hm i (c k))

theorem exists_minor_bounds {Ω κ : Type*} [Fintype κ] (hn : 2 ≤ n)
    (S : Finset Ω) {B : Ω → κ → Sq} (hB : ∀ w k, (B w k).PosSemidef)
    (hsize : Fintype.card κ * (n+1) + 1 ≤ n ^ 3) :
    ∃ (M : Sq) (T : Finset Ω), IsUnit M ∧ ‖M‖ ≤ (n : ℝ) ^ 2 ∧
      ((n : ℝ) ^ (8 * n))⁻¹ ≤ |M.det| ∧ T ⊆ S ∧ S.card ≤ 2 * T.card ∧
      ∀ w ∈ T, ∀ k, MinorBounds (hB w k) M := by
  obtain ⟨M, T, hM, hnM, hd, hT, ht, hg⟩ :=
    exists_flags hn S (fun w k => frame (hB w k)) hsize
  exact ⟨M, T, hM, hnM, hd, hT, ht, fun w hw k => minorBounds_of_projected (hB w k) hnM (hg w hw k)⟩

end Optimlib.SharedMeasurements
