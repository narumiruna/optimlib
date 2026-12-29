/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# PSD Jordan frames, projection and barrier normalization
-/

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JordanPSD

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "J" => jordanProduct_isJordanProduct (Fin 2)
local notation "U" => Matrix.unitaryGroup (Fin 2) ℝ

/-- The matrix rank of each primitive member is one, in any Jordan frame. -/
theorem frame_member_rank {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {c : κ → SymmetricMatrix ι} (hc : (jordanProduct_isJordanProduct ι).JordanFrame c) (i : κ) :
    (c i).toMatrix.rank = 1 :=
  (primitive_iff_rank_one (hc.idem i)).mp (hc.primitive i)

/-- A rotation with neither column on a coordinate axis. -/
def rotation : U :=
  ⟨!![3/5, -4/5; 4/5, 3/5], by
    apply Matrix.mem_unitaryGroup_iff.mpr
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]⟩

/-- These two primitive decompositions are not even permutations of one another. -/
theorem distinct_frames :
    (J).JordanFrame (columnProjector (1 : U)) ∧ (J).JordanFrame (columnProjector rotation) ∧
    ∀ i j, columnProjector (1 : U) i ≠ columnProjector rotation j := by
  refine ⟨columnProjector_jordanFrame _, columnProjector_jordanFrame _, ?_⟩
  intro i j he
  have h := congrArg (fun x : S => x.toMatrix 0 1) he
  fin_cases i <;> fin_cases j <;> norm_num [columnProjector_apply, rotation, Matrix.one_apply] at h

/-- The repeated root of the identity gives the same spectral function in both frames. -/
theorem repeated_spectralMap (f : ℝ → ℝ) :
    (J).jordanSpectrum 1 = {1, 1} ∧
    (J).spectralMap f 1 = ∑ i, f 1 • columnProjector (1 : U) i ∧
    (J).spectralMap f 1 = ∑ i, f 1 • columnProjector rotation i ∧
    (J).spectralMap f 1 = f 1 • (1 : S) := by
  have he (u : U) : (1 : S) = ∑ i, (1 : ℝ) • columnProjector u i := by
    simpa only [one_smul] using (columnProjector_jordanFrame u).sum_eq.symm
  have hf (u : U) := (J).spectralMap_eq_sum f
    (columnProjector_jordanFrame u).toSpectralIdempotents (he u)
  refine ⟨?_, hf 1, hf rotation, ?_⟩
  · rw [distinct_frames.1.jordanSpectrum_eq (he 1), Fin.univ_val_map]
    rfl
  · rw [hf rotation, ← Finset.smul_sum, distinct_frames.2.1.sum_eq]

/-- The identity is an idempotent but it is not primitive in size two. -/
theorem identity_not_primitive : ¬(J).Primitive 1 := by
  rw [primitive_iff_rank_one (jordanProduct_one _)]
  norm_num

/-- Zero-dimensional spectral sums are empty and the determinant is the empty product. -/
theorem empty_spectrum (x : SymmetricMatrix (Fin 0)) (f : ℝ → ℝ) :
    let h := jordanProduct_isJordanProduct (Fin 0)
    h.jordanRank = 0 ∧ h.jordanSpectrum x = 0 ∧ h.jordanTrace x = 0 ∧ h.jordanDet x = 1 ∧
      h.spectralMap f x = 0 := by
  intro h
  have hs := h.spectralMap_eq_sum f (columnProjector_jordanFrame _).toSpectralIdempotents
    (eq_sum_columnProjector x)
  simp [jordanRank_eq_card, IsJordanProduct.jordanTrace, IsJordanProduct.jordanDet,
    jordanSpectrum_eq_eigenvalues, hs]

/-- The rank-zero formula cannot give a conic barrier of the required positive degree. -/
theorem empty_degree_fails :
    let h := jordanProduct_isJordanProduct (Fin 0)
    ¬ConicBarrier h.squareCone negLogDet logDetHessian h.jordanRank := by
  intro h hb
  have hone := hb.one_le
  norm_num [h, jordanRank_eq_card] at hone

/-- A pair of rotated rank-one projectors is complementary. The projection keeps the first. -/
theorem complementary_projection :
    let p := columnProjector rotation 0
    let q := columnProjector rotation 1
    p ∈ K ∧ q ∈ K ∧ p.toMatrix * q.toMatrix = 0 ∧
    coneProjection (J).squareCone (p - q) = p ∧
    (J).spectralMap (fun t => max t 0) (p - q) = p ∧ (p - q).posPart = p := by
  intro p q
  have hf := columnProjector_jordanFrame rotation
  have hm (i) : columnProjector rotation i ∈ K := by
    simpa only [hf.idem] using jordanProduct_self_mem (columnProjector rotation i)
  have hz := (jordanProduct_eq_zero_iff_mul_eq_zero (hm 0) (hm 1)).mp
    (hf.orthogonal (by decide))
  have hp := (coneProjection_squareCone_sub_eq_iff_mul_eq_zero (hm 0) (hm 1)).mpr hz
  refine ⟨hm 0, hm 1, hz, hp, ?_, ?_⟩
  · rw [← IsJordanProduct.coneProjection_squareCone]
    exact hp
  · rw [← coneProjection_squareCone_eq_posPart]
    exact hp

/-- The scalar pair `(-1,0)` has zero product but fails the projection test. -/
theorem zero_product_without_feasibility :
    let x := -(1 : SymmetricMatrix (Fin 1))
    let h := jordanProduct_isJordanProduct (Fin 1)
    x.toMatrix * (0 : SymmetricMatrix (Fin 1)).toMatrix = 0 ∧ x ∉ h.squareCone ∧
      coneProjection h.squareCone (x - 0) ≠ x := by
  intro x h
  have hx : x ∉ h.squareCone := by
    rw [squareCone_eq_positiveSemidefiniteCone, mem_positiveSemidefiniteCone]
    intro hp
    have ht := hp.trace_nonneg
    norm_num [x] at ht
  exact ⟨by simp, hx, fun he => hx ((h.coneProjection_squareCone_sub_eq_iff x 0).mp he).1⟩

/-- A diagonal base point with arbitrary spectral coefficients. -/
def diag (a b : ℝ) : S := ofMatrix _ (Matrix.isHermitian_diagonal ![a, b])

/-- The off-diagonal test direction. -/
def exchange : S := ofMatrix !![0, 1; 1, 0] (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp)

theorem toMatrix_exchange : exchange.toMatrix = !![0, 1; 1, 0] := rfl

/-- In the coordinate frame even a discontinuous scalar function acts entrywise. -/
theorem spectralMap_diag (f : ℝ → ℝ) (a b : ℝ) :
    (J).spectralMap f (diag a b) = diag (f a) (f b) := by
  have hd : diag a b = ∑ i, ![a, b] i • columnProjector (1 : U) i := by
    apply SymmetricMatrix.ext
    rw [toMatrix_sum_columnProjector]
    simp [diag]
  rw [(J).spectralMap_eq_sum f distinct_frames.1.toSpectralIdempotents hd]
  apply SymmetricMatrix.ext
  rw [toMatrix_sum_columnProjector]
  simp [diag]

/-- The quadratic action on the exchange direction uses the product of the two coefficients. -/
theorem sandwich_exchange (a b : ℝ) :
    (J).quadraticRepresentation (diag a b) exchange = (a * b) • exchange := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [toMatrix_quadraticRepresentation, diag, toMatrix_exchange, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_comm]

/-- Each off-diagonal entry contributes once to the Frobenius trace pairing. -/
theorem exchange_trace :
    (J).jordanTrace (jordanProduct exchange exchange) = 2 ∧ ⟪exchange, exchange⟫ = 2 := by
  rw [jordanTrace_jordanProduct, inner_eq_trace]
  norm_num [toMatrix_exchange, Matrix.mul_fin_two, Matrix.trace_fin_two]

/-- The two-by-two barrier has degree two and acts on a noncommuting direction by `1/10`. -/
theorem barrier_noncommuting :
    let x := diag 2 5
    x ∈ interior (K : Set S) ∧ x.toMatrix * exchange.toMatrix ≠ exchange.toMatrix * x.toMatrix ∧
    (J).jordanDet x = 10 ∧ x.negLogDet = -Real.log 10 ∧
    gradient negLogDet x = -diag (1 / 2) (1 / 5) ∧
    x.logDetHessian exchange = (1 / 10 : ℝ) • exchange ∧ -⟪gradient negLogDet x, x⟫ = 2 := by
  intro x
  have hx : x ∈ interior (K : Set S) := by
    rw [mem_interior_positiveSemidefiniteCone_iff]
    norm_num [x, diag, Matrix.posDef_diagonal_iff]
  have hd : (J).jordanDet x = 10 := by
    norm_num [jordanDet_eq_det, x, diag, Matrix.det_diagonal, Fin.prod_univ_two]
  refine ⟨hx, ?_, hd, by rw [negLogDet_eq_neg_log_jordanDet hx, hd], ?_, ?_, ?_⟩
  · intro he
    have h := congrArg (fun A => A 0 1) he
    norm_num [x, diag, toMatrix_exchange, Matrix.mul_apply, Fin.sum_univ_two] at h
  · rw [gradient_negLogDet_eq_neg_spectralMap_inv hx, spectralMap_diag]
    norm_num
  · rw [logDetHessian_eq_quadraticRepresentation hx, spectralMap_diag, sandwich_exchange]
    norm_num
  · rw [negLogDet_degree hx]
    norm_num

/-- Singular matrices are outside the barrier domain. The total matrix inverse vanishes,
whereas the spectral reciprocal keeps the positive eigenspace. -/
theorem singular_boundary :
    let p := diag 1 0
    p ∈ K ∧ p ∉ interior (K : Set S) ∧ (J).jordanDet p = 0 ∧ sdpLogBarrier p = ⊤ ∧
    (J).spectralMap (·⁻¹) p = p ∧
    p.logDetHessian p ≠ (J).quadraticRepresentation ((J).spectralMap (·⁻¹) p) p := by
  intro p
  have hd : p.toMatrix.det = 0 := by
    norm_num [p, diag, Matrix.det_diagonal, Fin.prod_univ_two]
  have hn : ¬p.toMatrix.PosDef := fun hp => hp.det_pos.ne' hd
  have hs : (J).spectralMap (·⁻¹) p = p := by rw [spectralMap_diag, inv_one, inv_zero]
  refine ⟨?_, fun h => hn (mem_interior_positiveSemidefiniteCone_iff.mp h),
    (jordanDet_eq_det p).trans hd, by_contradiction fun h => hn (sdpLogBarrier_ne_top_iff.mp h),
    hs, ?_⟩
  · norm_num [p, diag, Matrix.posSemidef_diagonal_iff]
  · have hi := Matrix.nonsing_inv_apply_not_isUnit p.toMatrix (by simp [hd])
    intro he
    rw [hs] at he
    have h := congrArg (fun x : S => x.toMatrix 0 0) he
    simp only [toMatrix_logDetHessian, hi, Matrix.zero_mul, toMatrix_quadraticRepresentation] at h
    norm_num [p, diag, Matrix.diagonal_mul_diagonal] at h

/-- A positive determinant alone does not suffice in even matrix size. -/
theorem negative_identity :
    (J).jordanDet (-1) = 1 ∧ -(1 : S) ∉ interior (K : Set S) := by
  constructor
  · norm_num [jordanDet_eq_det, Matrix.det_fin_two]
  · intro h
    have ht := (mem_interior_positiveSemidefiniteCone_iff.mp h).posSemidef.trace_nonneg
    norm_num at ht

end Optimlib.Examples.JordanPSD

#print axioms Optimlib.SymmetricMatrix.toMatrix_quadraticRepresentation
#print axioms Optimlib.SymmetricMatrix.trace_eq_rank_of_idempotent
#print axioms Optimlib.SymmetricMatrix.primitive_of_rank_one
#print axioms Optimlib.SymmetricMatrix.columnProjector
#print axioms Optimlib.SymmetricMatrix.toMatrix_columnProjector
#print axioms Optimlib.SymmetricMatrix.columnProjector_apply
#print axioms Optimlib.SymmetricMatrix.rank_columnProjector
#print axioms Optimlib.SymmetricMatrix.toMatrix_sum_columnProjector
#print axioms Optimlib.SymmetricMatrix.columnProjector_jordanFrame
#print axioms Optimlib.SymmetricMatrix.eq_sum_columnProjector
#print axioms Optimlib.SymmetricMatrix.primitive_iff_rank_one
#print axioms Optimlib.SymmetricMatrix.toMatrix_spectralMap
#print axioms Optimlib.SymmetricMatrix.spectralMap_sqrt
#print axioms Optimlib.SymmetricMatrix.squareCone_eq_positiveSemidefiniteCone
#print axioms Optimlib.SymmetricMatrix.coneProjection_squareCone_eq_posPart
#print axioms Optimlib.SymmetricMatrix.spectralMap_posPart
#print axioms Optimlib.SymmetricMatrix.coneProjection_squareCone_sub_eq_iff_mul_eq_zero
#print axioms Optimlib.SymmetricMatrix.jordanRank_eq_card
#print axioms Optimlib.SymmetricMatrix.jordanSpectrum_eq_eigenvalues
#print axioms Optimlib.SymmetricMatrix.jordanTrace_eq_trace
#print axioms Optimlib.SymmetricMatrix.jordanTrace_jordanProduct
#print axioms Optimlib.SymmetricMatrix.jordanDet_eq_det
#print axioms Optimlib.SymmetricMatrix.sdpLogBarrier_eq_neg_log_jordanDet
#print axioms Optimlib.SymmetricMatrix.negLogDet_eq_neg_log_jordanDet
#print axioms Optimlib.SymmetricMatrix.toMatrix_spectralMap_inv
#print axioms Optimlib.SymmetricMatrix.gradient_negLogDet_eq_neg_spectralMap_inv
#print axioms Optimlib.SymmetricMatrix.logDetHessian_eq_quadraticRepresentation
#print axioms Optimlib.SymmetricMatrix.negLogDet_degree
#print axioms Optimlib.SymmetricMatrix.conicBarrier_negLogDet_jordanRank
#print axioms Optimlib.Examples.JordanPSD.frame_member_rank
#print axioms Optimlib.Examples.JordanPSD.rotation
#print axioms Optimlib.Examples.JordanPSD.distinct_frames
#print axioms Optimlib.Examples.JordanPSD.repeated_spectralMap
#print axioms Optimlib.Examples.JordanPSD.identity_not_primitive
#print axioms Optimlib.Examples.JordanPSD.empty_spectrum
#print axioms Optimlib.Examples.JordanPSD.empty_degree_fails
#print axioms Optimlib.Examples.JordanPSD.complementary_projection
#print axioms Optimlib.Examples.JordanPSD.zero_product_without_feasibility
#print axioms Optimlib.Examples.JordanPSD.diag
#print axioms Optimlib.Examples.JordanPSD.exchange
#print axioms Optimlib.Examples.JordanPSD.toMatrix_exchange
#print axioms Optimlib.Examples.JordanPSD.spectralMap_diag
#print axioms Optimlib.Examples.JordanPSD.sandwich_exchange
#print axioms Optimlib.Examples.JordanPSD.exchange_trace
#print axioms Optimlib.Examples.JordanPSD.barrier_noncommuting
#print axioms Optimlib.Examples.JordanPSD.singular_boundary
#print axioms Optimlib.Examples.JordanPSD.negative_identity
