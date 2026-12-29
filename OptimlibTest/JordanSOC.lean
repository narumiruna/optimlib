/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Jordan frames and barrier scaling on Lorentz cones

Compare a repeated eigenvalue on a two-dimensional cone with a single
eigenvalue on the scalar ray. Test the domain restrictions separately.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.JordanSOC

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "J" => socJordanProduct_isJordanProduct ℝ
local notation "K" => (secondOrderCone ℝ : Set V)

/-- The two primitive frame elements split the unit. -/
theorem unit_splits : ¬ (J).Primitive (socUnit ℝ) := by
  have hf := soc_jordanFrame (w := (1 : ℝ)) norm_one
  have he := hf.sum_eq
  rw [Fintype.sum_bool] at he
  intro h
  exact (h.indecomposable _ _ (hf.idem true) (hf.idem false)
    (hf.orthogonal (by decide : true ≠ false)) he.symm).elim (hf.ne_zero true) (hf.ne_zero false)

/-- Normalizing the zero spatial component cannot supply a primitive frame element. -/
theorem zero_direction : ¬ (J).Primitive (socFrameMax (0 : ℝ)) := by
  intro h
  have he := h.idem
  norm_num [socFrameMax, socJordanProduct, WithLp.ext_iff, Prod.ext_iff] at he

/-- The scalar axis has a repeated coefficient, not a single coefficient. -/
theorem repeated_axis :
    let x := vec (3, 0)
    (J).jordanRank = 2 ∧ (J).jordanTrace x = 6 ∧ (J).jordanDet x = 9 ∧
      socLogBarrier x = -Real.log 9 ∧ -⟪gradient socLogBarrier x, x⟫ = 2 := by
  intro x
  have hx : x ∈ interior K := by norm_num [mem_interior_secondOrderCone, x]
  refine ⟨soc_jordanRank, ?_, ?_, ?_, socLogBarrier_degree hx⟩
  · norm_num [soc_jordanTrace, x]
  · norm_num [soc_jordanDet_eq_socDet, socDet, x]
  · rw [socLogBarrier_eq_neg_log_jordanDet hx, soc_jordanDet_eq_socDet]
    norm_num [socDet, x]

/-- Jordan projection of (1,3) and its complementary correction use opposite boundary rays. -/
theorem projected_pair :
    coneProjection (J).squareCone (vec (1, 3)) = vec (2, 2) ∧
      (vec (2, 2), vec (1, -1)) ∈ socComplementaritySet ℝ := by
  constructor
  · rw [soc_coneProjection_squareCone, socPosPart_of_middle (by norm_num) (by norm_num)]
    norm_num [NormedSpace.normalize, WithLp.ext_iff, Prod.ext_iff]
  · apply (socJordanProduct_eq_zero_iff_mem_socComplementaritySet (by norm_num) (by norm_num)).mp
    norm_num [socJordanProduct, WithLp.ext_iff, Prod.ext_iff]

/-- A feasible boundary point has no Jordan inverse. -/
theorem singular_boundary :
    let x := vec (1, 1)
    x ∈ (J).squareCone ∧ (J).jordanDet x = 0 ∧ x ∉ interior K ∧
      ¬ ∃ y, socJordanProduct x y = socUnit ℝ := by
  intro x
  refine ⟨by rw [soc_squareCone]; norm_num [x], ?_, ?_, ?_⟩
  · norm_num [x, soc_jordanDet_eq_socDet, socDet]
  · norm_num [x, mem_interior_secondOrderCone]
  · rintro ⟨y, hy⟩
    norm_num [x, socJordanProduct, socUnit, WithLp.ext_iff, Prod.ext_iff] at hy
    linarith

/-- Positive canonical determinant does not suffice for membership on the positive sheet. -/
theorem negative_unit :
    0 < (J).jordanDet (-socUnit ℝ) ∧ -socUnit ℝ ∉ interior ((J).squareCone : Set V) := by
  rw [soc_jordanDet_eq_socDet, soc_squareCone]
  have h := socDet_neg_socUnit (E := ℝ)
  exact ⟨h.1.symm ▸ zero_lt_one, h.2⟩

/-- The off-axis inverse changes the sign of the spatial component. -/
theorem off_axis :
    let x := vec (2, 1)
    let d := vec (0, 1)
    (J).jordanTrace (socJordanProduct x d) = 2 ∧
      (J).spectralMap (·⁻¹) x = vec (2 / 3, -1 / 3) ∧
      gradient socLogBarrier x = vec (-4 / 3, 2 / 3) ∧
      socLogBarrierHessian x d = vec (-8 / 9, 10 / 9) := by
  intro x d
  have hx : x ∈ interior K := by norm_num [mem_interior_secondOrderCone, x]
  rw [soc_jordanTrace_prod, gradient_socLogBarrier_eq_spectralMap hx,
    socLogBarrierHessian_eq_quadraticRepresentation hx, soc_spectralMap_inv hx,
    soc_quadraticRepresentation]
  norm_num [x, d, socDet, socReflect, WithLp.ext_iff, Prod.ext_iff, WithLp.prod_inner_apply]

/-- A transverse direction in three dimensions tests the full quadratic representation. -/
theorem transverse_hessian :
    let x := WithLp.toLp 2 ((2 : ℝ), vec (1, 0))
    let d := WithLp.toLp 2 ((0 : ℝ), vec (0, 1))
    socLogBarrierHessian x d = (2 / 3 : ℝ) • d := by
  intro x d
  have hx : x ∈ interior (secondOrderCone V : Set _) := by
    norm_num [x, mem_interior_secondOrderCone, WithLp.prod_norm_eq_of_L2]
  rw [socLogBarrierHessian_eq_quadraticRepresentation hx, soc_spectralMap_inv hx,
    soc_quadraticRepresentation]
  norm_num [x, d, socDet, socReflect, WithLp.ext_iff, Prod.ext_iff, WithLp.prod_inner_apply,
    WithLp.prod_norm_sq_eq_of_L2]

local notation "E₀" => EuclideanSpace ℝ (Fin 0)
local notation "V₀" => WithLp 2 (ℝ × E₀)
local notation "ray" => (fun s : ℝ => WithLp.toLp 2 (s, (0 : E₀)))
local notation "J₀" => socJordanProduct_isJordanProduct E₀
local notation "K₀" => (secondOrderCone E₀ : Set V₀)

/-- The trace and determinant now count one coefficient, but the degree is still two. -/
theorem scalar_ray :
    let x := ray 3
    (J₀).jordanRank = 1 ∧ (J₀).jordanTrace x = 3 ∧ (J₀).jordanDet x = 3 ∧
      (J₀).jordanTrace (socJordanProduct x x) = 9 ∧
      socLogBarrier x = -2 * Real.log 3 ∧ socLogBarrier x ≠ -Real.log 3 ∧
      -⟪gradient socLogBarrier x, x⟫ = 2 := by
  intro x
  have hx : x ∈ interior K₀ := by norm_num [x, mem_interior_secondOrderCone]
  have hv : socLogBarrier x = -2 * Real.log 3 := by
    rw [socLogBarrier_eq_neg_two_log_jordanDet hx, soc_jordanDet_scalar]
    rfl
  refine ⟨soc_jordanRank_scalar, soc_jordanTrace_scalar x, soc_jordanDet_scalar x, ?_, hv,
    ?_, socLogBarrier_degree hx⟩
  · norm_num [soc_jordanTrace_prod_scalar, x, WithLp.prod_inner_apply]
  · linarith [Real.log_pos (by norm_num : (1 : ℝ) < 3)]

/-- The scalar gradient and Hessian also have the factor two. -/
theorem scalar_derivatives :
    gradient socLogBarrier (ray 3) = ray (-2 / 3) ∧
      socLogBarrierHessian (ray 3) (ray 1) = ray (2 / 9) := by
  have hx : ray 3 ∈ interior K₀ := by norm_num [mem_interior_secondOrderCone]
  rw [gradient_socLogBarrier_eq_spectralMap hx, socLogBarrierHessian_eq_quadraticRepresentation hx,
    soc_spectralMap_inv hx, soc_quadraticRepresentation]
  norm_num [socDet, socReflect, WithLp.ext_iff, Prod.ext_iff, WithLp.prod_inner_apply]

/-- On the scalar ray, squaring loses the sign and a zero product loses feasibility. -/
theorem scalar_negative :
    let x := ray (-1)
    (J₀).jordanDet x = -1 ∧ socDet x = 1 ∧ x ∉ interior K₀ ∧
      socJordanProduct x 0 = 0 ∧ (x, 0) ∉ socComplementaritySet E₀ := by
  intro x
  have he : x = -socUnit E₀ := by simp [x, socUnit, WithLp.ext_iff]
  have hn := socDet_neg_socUnit (E := E₀)
  refine ⟨soc_jordanDet_scalar x, he.symm ▸ hn.1, he.symm ▸ hn.2, ?_, ?_⟩
  · simp [socJordanProduct, WithLp.ext_iff]
  · rw [soc_mem_complementarity_iff, soc_squareCone]
    norm_num [x]

end Optimlib.Examples.JordanSOC

#print axioms Optimlib.socFrameMax_primitive
#print axioms Optimlib.socFrameMin_primitive
#print axioms Optimlib.soc_jordanFrame
#print axioms Optimlib.socUnit_primitive
#print axioms Optimlib.soc_primitive_iff_eq_socUnit
#print axioms Optimlib.soc_jordanFrame_scalar
#print axioms Optimlib.soc_jordanRank_scalar
#print axioms Optimlib.soc_jordanTrace_scalar
#print axioms Optimlib.soc_jordanTrace_prod_scalar
#print axioms Optimlib.soc_jordanDet_scalar
#print axioms Optimlib.soc_jordanRank
#print axioms Optimlib.soc_jordanTrace
#print axioms Optimlib.soc_jordanTrace_prod
#print axioms Optimlib.soc_jordanDet
#print axioms Optimlib.soc_spectralMap_eq
#print axioms Optimlib.soc_squareCone
#print axioms Optimlib.soc_coneProjection_squareCone
#print axioms Optimlib.soc_mem_complementarity_iff
#print axioms Optimlib.socJordanProduct_eq_zero_iff_mem_socComplementaritySet
#print axioms Optimlib.soc_quadraticRepresentation
#print axioms Optimlib.socDet_neg_socUnit
#print axioms Optimlib.soc_jordanDet_eq_socDet
#print axioms Optimlib.socDet_eq_jordanDet_sq
#print axioms Optimlib.soc_spectralMap_inv
#print axioms Optimlib.socLogBarrier_eq_neg_log_jordanDet
#print axioms Optimlib.socLogBarrier_eq_neg_two_log_jordanDet
#print axioms Optimlib.gradient_socLogBarrier_eq_spectralMap
#print axioms Optimlib.socLogBarrierHessian_eq_quadraticRepresentation
#print axioms Optimlib.socLogBarrier_degree
#print axioms Optimlib.Examples.JordanSOC.unit_splits
#print axioms Optimlib.Examples.JordanSOC.zero_direction
#print axioms Optimlib.Examples.JordanSOC.repeated_axis
#print axioms Optimlib.Examples.JordanSOC.projected_pair
#print axioms Optimlib.Examples.JordanSOC.singular_boundary
#print axioms Optimlib.Examples.JordanSOC.negative_unit
#print axioms Optimlib.Examples.JordanSOC.off_axis
#print axioms Optimlib.Examples.JordanSOC.transverse_hessian
#print axioms Optimlib.Examples.JordanSOC.scalar_ray
#print axioms Optimlib.Examples.JordanSOC.scalar_derivatives
#print axioms Optimlib.Examples.JordanSOC.scalar_negative
