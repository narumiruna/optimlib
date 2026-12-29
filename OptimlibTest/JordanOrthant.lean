/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Coordinate frames, complementarity and the orthant barrier

The algebra also works in dimension zero. A conic barrier has positive
degree, and testing the product alone does not enforce feasibility.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JordanOrthant

local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "J" => orthantJordanProduct_isJordanProduct (Fin 2)
local notation "K" => nonnegOrthant (Fin 2)
local notation "u₀" => (!₂[4, 0] : V)
local notation "v₀" => (!₂[0, 9] : V)
local notation "z₀" => (!₂[4, -9] : V)
local notation "x₀" => (!₂[2, 3] : V)

/-- The mixed-sign input loses just its negative coordinate. -/
theorem mixed_projection :
    coneProjection (J).squareCone z₀ = z₀⁺ ∧ coneProjection (J).squareCone z₀ = u₀ := by
  refine ⟨orthant_coneProjection_squareCone _, ?_⟩
  rw [orthant_coneProjection_squareCone]
  ext i
  change max _ (0 : ℝ) = _
  fin_cases i <;> norm_num

/-- Both nonzero factors are feasible, with disjoint supports. -/
theorem complementary_pair :
    u₀ ∈ K ∧ v₀ ∈ K ∧ (∀ i, u₀ i * v₀ i = 0) ∧ ⟪u₀, v₀⟫ = 0 ∧
      coneProjection (J).squareCone (u₀ - v₀) = u₀ := by
  have hu : u₀ ∈ K := by norm_num [Fin.forall_fin_two]
  have hv : v₀ ∈ K := by norm_num [Fin.forall_fin_two]
  have hm : ∀ i, u₀ i * v₀ i = 0 := by norm_num [Fin.forall_fin_two]
  exact ⟨hu, hv, hm, (orthant_inner_eq_zero_iff hu hv).mpr hm,
    (orthant_coneProjection_squareCone_sub_eq_iff hu hv).mpr hm⟩

/-- On the ray, `-1` times zero passes the product test but not the projection test. -/
theorem negative_times_zero :
    let x : EuclideanSpace ℝ (Fin 1) := !₂[-1]
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let C := (orthantJordanProduct_isJordanProduct (Fin 1)).squareCone
    (∀ i, x i * y i = 0) ∧ orthantJordanProduct x y = 0 ∧
      x ∉ C ∧ y ∈ C ∧ coneProjection C (x - y) ≠ x := by
  intro x y C
  have hm : ∀ i, x i * y i = 0 := by simp [y]
  have hx : x ∉ C := by norm_num [C, orthant_squareCone, x, Fin.forall_fin_one]
  refine ⟨hm, (orthantJordanProduct_eq_zero_iff x y).mpr hm, hx, C.zero_mem, ?_⟩
  intro he
  exact hx (((orthantJordanProduct_isJordanProduct (Fin 1)).coneProjection_squareCone_sub_eq_iff
    x y).mp he).1

/-- The first coordinate line is primitive in the two-element Jordan frame. -/
theorem coordinate_frame :
    (J).JordanFrame (EuclideanSpace.basisFun (Fin 2) ℝ) ∧ (J).Primitive !₂[1, 0] := by
  refine ⟨orthant_jordanFrame _, ?_⟩
  have he : EuclideanSpace.basisFun (Fin 2) ℝ 0 = !₂[1, 0] := by
    ext i
    fin_cases i <;> simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single]
  rw [← he]
  exact orthant_basisFun_primitive _

/-- A repeated coefficient still contributes twice to the trace and determinant. -/
theorem repeated_spectrum :
    let z := (3 : ℝ) • orthantUnit (Fin 2)
    (J).jordanRank = 2 ∧ (J).jordanSpectrum z = Multiset.replicate 2 3 ∧
      (J).jordanTrace z = 6 ∧ (J).jordanDet z = 9 := by
  intro z
  have hc : z.ofLp = fun _ => (3 : ℝ) := by funext i; simp [z]
  rw [orthant_jordanRank, orthant_jordanSpectrum, orthant_jordanTrace, orthant_jordanDet,
    hc, Multiset.map_const']
  norm_num [Fin.sum_univ_two, Fin.prod_univ_two]

/-- The trace pairing is unscaled even for signed, nonorthogonal vectors. -/
theorem trace_scale :
    (J).jordanTrace (orthantJordanProduct x₀ z₀) = ⟪x₀, z₀⟫ ∧ ⟪x₀, z₀⟫ = -19 := by
  refine ⟨orthant_jordanTrace_prod _ _, ?_⟩
  norm_num [PiLp.inner_apply, Fin.sum_univ_two]

local notation "J₀" => orthantJordanProduct_isJordanProduct (Fin 0)

/-- With no indices, the frame is empty and the empty determinant is one. -/
theorem empty_frame :
    (J₀).JordanFrame (EuclideanSpace.basisFun (Fin 0) ℝ) ∧ orthantUnit (Fin 0) = 0 ∧
      (J₀).jordanRank = 0 ∧ (J₀).jordanTrace 0 = 0 ∧ (J₀).jordanDet 0 = 1 := by
  refine ⟨orthant_jordanFrame _, Subsingleton.elim _ _, ?_⟩
  simp [orthant_jordanRank, orthant_jordanTrace, orthant_jordanDet]

/-- A rank-zero model cannot supply the positive degree in `ConicBarrier`. -/
theorem zero_degree_failure :
    ¬ ConicBarrier (J₀).squareCone lpLogBarrier lpBarrierHessian (J₀).jordanRank := by
  intro h
  have hd := h.one_le
  norm_num [orthant_jordanRank] at hd

/-- A zero coordinate prevents any Jordan inverse at this nonzero boundary point. -/
theorem boundary_no_inverse :
    u₀ ∈ K ∧ u₀ ∉ interior (K : Set V) ∧ (J).jordanDet u₀ = 0 ∧
      ∀ y : V, orthantJordanProduct u₀ y ≠ orthantUnit (Fin 2) := by
  refine ⟨complementary_pair.1, ?_, ?_, ?_⟩
  · norm_num [mem_interior_nonnegOrthant, Fin.forall_fin_two]
  · norm_num [orthant_jordanDet, Fin.prod_univ_two]
  · intro y h
    have h₁ := congrArg (fun z : V => z 1) h
    norm_num at h₁

/-- Even a strictly positive determinant does not certify strict feasibility. -/
theorem positive_det_outside :
    (J).jordanDet (-orthantUnit (Fin 2)) = 1 ∧
      -orthantUnit (Fin 2) ∉ interior (K : Set V) := by
  norm_num [orthant_jordanDet, Fin.prod_univ_two, mem_interior_nonnegOrthant, Fin.forall_fin_two]

/-- A positive point of unequal coordinates and a direction of mixed signs test both scales. -/
theorem barrier_scales :
    x₀ ∈ interior (K : Set V) ∧ lpLogBarrier x₀ = -Real.log 6 ∧
      gradient lpLogBarrier x₀ = !₂[-1 / 2, -1 / 3] ∧
      lpBarrierHessian x₀ z₀ = !₂[1, -1] ∧ -⟪gradient lpLogBarrier x₀, x₀⟫ = 2 ∧
      ConicBarrier (J).squareCone lpLogBarrier lpBarrierHessian (J).jordanRank := by
  have hx : x₀ ∈ interior (K : Set V) := by
    norm_num [mem_interior_nonnegOrthant, Fin.forall_fin_two]
  refine ⟨hx, ?_, ?_, ?_, ?_, orthantBarrier_jordanRank _⟩
  · rw [lpLogBarrier_eq_neg_log_jordanDet hx]
    norm_num [orthant_jordanDet, Fin.prod_univ_two]
  · rw [gradient_lpLogBarrier_eq_neg_spectralMap_inv hx]
    ext i
    fin_cases i <;> norm_num [orthant_spectralMap_apply]
  · rw [lpBarrierHessian_eq_quadraticRepresentation hx]
    ext i
    fin_cases i <;> norm_num [orthant_quadraticRepresentation_apply, orthant_spectralMap_apply]
  · rw [lpLogBarrier_degree hx]
    norm_num

end Optimlib.Examples.JordanOrthant

#print axioms Optimlib.orthantJordanProduct
#print axioms Optimlib.orthantUnit
#print axioms Optimlib.orthantJordanProduct_apply
#print axioms Optimlib.orthantUnit_apply
#print axioms Optimlib.orthantJordanProduct_eq_zero_iff
#print axioms Optimlib.orthantJordanProduct_isJordanProduct
#print axioms Optimlib.orthant_basisFun_primitive
#print axioms Optimlib.orthant_jordanFrame
#print axioms Optimlib.orthant_spectralMap_apply
#print axioms Optimlib.orthant_quadraticRepresentation_apply
#print axioms Optimlib.orthant_jordanRank
#print axioms Optimlib.orthant_jordanSpectrum
#print axioms Optimlib.orthant_jordanTrace
#print axioms Optimlib.orthant_jordanTrace_prod
#print axioms Optimlib.orthant_jordanDet
#print axioms Optimlib.orthant_squareCone
#print axioms Optimlib.orthant_coneProjection_squareCone
#print axioms Optimlib.orthant_inner_eq_zero_iff
#print axioms Optimlib.orthant_coneProjection_squareCone_sub_eq_iff
#print axioms Optimlib.lpLogBarrier_eq_neg_log_jordanDet
#print axioms Optimlib.gradient_lpLogBarrier_eq_neg_spectralMap_inv
#print axioms Optimlib.lpBarrierHessian_eq_quadraticRepresentation
#print axioms Optimlib.lpLogBarrier_degree
#print axioms Optimlib.orthantBarrier_jordanRank
#print axioms Optimlib.Examples.JordanOrthant.mixed_projection
#print axioms Optimlib.Examples.JordanOrthant.complementary_pair
#print axioms Optimlib.Examples.JordanOrthant.negative_times_zero
#print axioms Optimlib.Examples.JordanOrthant.coordinate_frame
#print axioms Optimlib.Examples.JordanOrthant.repeated_spectrum
#print axioms Optimlib.Examples.JordanOrthant.trace_scale
#print axioms Optimlib.Examples.JordanOrthant.empty_frame
#print axioms Optimlib.Examples.JordanOrthant.zero_degree_failure
#print axioms Optimlib.Examples.JordanOrthant.boundary_no_inverse
#print axioms Optimlib.Examples.JordanOrthant.positive_det_outside
#print axioms Optimlib.Examples.JordanOrthant.barrier_scales
