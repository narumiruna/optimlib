/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# SOC projection Jacobians and directional remainders

Check all six regions in the plane. A transverse direction distinguishes the
mixed weights in dimension three. On the scalar ray the mixed family vanishes.
-/

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SOCSemismooth

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)
local notation "P" => coneProjection (secondOrderCone ℝ)
local notation "D" => socProjectionDirectionalDeriv
local notation "IdOp" => ContinuousLinearMap.id ℝ V

/-- The derivative is taken at the displaced input, not at the base point. -/
def QuadraticRemainder {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (x : WithLp 2 (ℝ × E)) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
    ‖coneProjection (secondOrderCone E) y - coneProjection (secondOrderCone E) x -
      D y (y - x)‖ ≤ C * ‖y - x‖ ^ 2

/-- Even directions pointing out of the cone pass unchanged in its interior. -/
theorem interior :
    bJacobian P (vec (2, 1)) = {IdOp} ∧ (∀ d, D (vec (2, 1)) d = d) ∧
      QuadraticRemainder (vec (2, 1)) := by
  refine ⟨bJacobian_socProjection_interior (by norm_num), ?_,
    socProjectionDirectionalDeriv_quadratic _⟩
  intro d
  norm_num [socProjectionDirectionalDeriv]

/-- All directions are killed in the open negative cone. -/
theorem negative_interior :
    bJacobian P (vec (-2, 1)) = {0} ∧ (∀ d, D (vec (-2, 1)) d = 0) ∧
      QuadraticRemainder (vec (-2, 1)) := by
  refine ⟨bJacobian_socProjection_neg_interior (by norm_num), ?_,
    socProjectionDirectionalDeriv_quadratic _⟩
  intro d
  norm_num [socProjectionDirectionalDeriv]

/-- The midpoint input uses weight one half and projects the axial direction onto the diagonal. -/
theorem mixed :
    bJacobian P (vec (0, 1)) = {(socProjectionMixedCLM (1 : ℝ) (1 / 2))} ∧
    D (vec (0, 1)) (socUnit ℝ) = vec (1 / 2, 1 / 2) ∧ QuadraticRemainder (vec (0, 1)) := by
  refine ⟨?_, ?_, socProjectionDirectionalDeriv_quadratic _⟩
  · rw [bJacobian_socProjection_middle (by norm_num) (by norm_num)]
    norm_num [NormedSpace.normalize]
  · apply WithLp.ofLp_injective
    norm_num [socProjectionDirectionalDeriv, socFrameMax, socUnit, NormedSpace.normalize]

/-- On the positive boundary the inward and outward derivatives come from different endpoints. -/
theorem positive_boundary :
    bJacobian P (vec (1, 1)) = {IdOp, socProjectionMixedCLM (1 : ℝ) 1} ∧
    D (vec (1, 1)) (socUnit ℝ) = socUnit ℝ ∧
    D (vec (1, 1)) (-socUnit ℝ) = vec (-1 / 2, -1 / 2) ∧
    QuadraticRemainder (vec (1, 1)) := by
  refine ⟨?_, ?_, ?_, socProjectionDirectionalDeriv_quadratic _⟩
  · rw [bJacobian_socProjection_boundary (by norm_num) (by norm_num)]
    norm_num [NormedSpace.normalize]
  · norm_num [socProjectionDirectionalDeriv, socUnit]
  · apply WithLp.ofLp_injective
    norm_num [socProjectionDirectionalDeriv, socUnit, socFrameMin, NormedSpace.normalize]

/-- The other boundary instead admits zero and the weight-zero mixed derivative. -/
theorem negative_boundary :
    bJacobian P (vec (-1, 1)) = {0, socProjectionMixedCLM (1 : ℝ) 0} ∧
    D (vec (-1, 1)) (-socUnit ℝ) = 0 ∧
    D (vec (-1, 1)) (socUnit ℝ) = vec (1 / 2, 1 / 2) ∧
    QuadraticRemainder (vec (-1, 1)) := by
  refine ⟨?_, ?_, ?_, socProjectionDirectionalDeriv_quadratic _⟩
  · rw [bJacobian_socProjection_neg_boundary (by norm_num) (by norm_num)]
    norm_num [NormedSpace.normalize]
  · norm_num [socProjectionDirectionalDeriv, socUnit]
  · apply WithLp.ofLp_injective
    norm_num [socProjectionDirectionalDeriv, socUnit, socFrameMax, NormedSpace.normalize]

/-- The midpoint of the two negative-boundary operators is Clarke but not Bouligand. -/
theorem midpoint_not_bouligand :
    let A := socProjectionMixedCLM (1 : ℝ) 0
    (1 / 2 : ℝ) • A ∈ clarkeJacobian P (vec (-1, 1)) ∧
    (1 / 2 : ℝ) • A ∉ bJacobian P (vec (-1, 1)) := by
  intro A
  rw [clarkeJacobian, negative_boundary.1, convexHull_pair]
  constructor
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [A]⟩
  · have he : (((1 / 2 : ℝ) • A) (socUnit ℝ)).fst = 1 / 4 := by
      change ((1 / 2 : ℝ) • A (socUnit ℝ)).fst = 1 / 4
      norm_num [A, socProjectionMixedCLM_apply, socProjectionMixedDeriv, socUnit, socFrameMax]
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (h | h) <;> rw [h] at he <;>
      norm_num [socProjectionMixedCLM_apply, socProjectionMixedDeriv, socUnit, socFrameMax] at he

/-- At the vertex homogeneity makes the radial remainder identically zero, not just quadratic. -/
theorem vertex_remainder (y : V) : P y - P 0 - D y (y - 0) = 0 := by
  have h0 : P 0 = 0 := by
    rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_mem (by simp)]
  rw [h0, sub_zero, sub_zero, sub_eq_zero]
  apply tendsto_nhds_unique _ (tendsto_socProjection_slope y y)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show y + t • y = (1 + t) • y by rw [add_smul, one_smul],
    coneProjection_secondOrderCone_smul (by positivity), add_smul, one_smul,
    add_sub_cancel_left, inv_smul_smul₀ ht.ne']

/-- Strong semismoothness does not force Fréchet differentiability. -/
theorem vertex_not_odd :
    StronglySemismoothAt P 0 ∧ D 0 (socUnit ℝ) = socUnit ℝ ∧ D 0 (-socUnit ℝ) = 0 ∧
    D 0 (-socUnit ℝ) ≠ -D 0 (socUnit ℝ) ∧ ¬DifferentiableAt ℝ P 0 := by
  refine ⟨stronglySemismoothAt_socProjection _, ?_, ?_,
    socProjectionDirectionalDeriv_not_odd (by simp), ?_⟩
  · simpa [socProjectionDirectionalDeriv] using
      socPosPart_of_mem (show socUnit ℝ ∈ secondOrderCone ℝ by simp [socUnit])
  · simpa [socProjectionDirectionalDeriv] using
      socPosPart_of_neg_mem (x := -socUnit ℝ) (by simp [socUnit])
  · simp [differentiableAt_socProjection_iff]

/-- All weights, including the endpoints, are detected on the direction perpendicular to `w`. -/
theorem vertex_transverse {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let A := socProjectionMixedCLM (vec (1, 0)) t
    A ∈ bJacobian (coneProjection (secondOrderCone V)) 0 ∧
      A (WithLp.toLp 2 (0, vec (0, 1))) = WithLp.toLp 2 (0, vec (0, t)) := by
  intro A
  constructor
  · rw [mem_bJacobian_socProjection_zero]
    exact .inr (.inr ⟨vec (1, 0), by norm_num, t, ht, rfl⟩)
  · apply WithLp.ofLp_injective
    norm_num [A, socProjectionMixedCLM_apply, socProjectionMixedDeriv,
      WithLp.prod_inner_apply, Real.inner_apply]
    apply WithLp.ofLp_injective
    simp

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "R" => WithLp 2 (ℝ × Ray)
local notation "Pr" => coneProjection (secondOrderCone Ray)

/-- With no spatial direction available the vertex has exactly two Bouligand slopes. -/
theorem ray_vertex :
    bJacobian Pr 0 = {ContinuousLinearMap.id ℝ R, 0} ∧
    (∀ d : R, D 0 d = WithLp.toLp 2 (max d.fst 0, 0)) ∧
    (∀ x : R, QuadraticRemainder x) := by
  refine ⟨?_, ?_, fun x => socProjectionDirectionalDeriv_quadratic x⟩
  · have hw (w : Ray) : ‖w‖ ≠ 1 := by simp [show w = 0 from Subsingleton.elim _ _]
    ext A
    simp [mem_bJacobian_socProjection_zero, hw]
  · intro d
    simp [socProjectionDirectionalDeriv, socPosPart,
      socSpectralMap_of_snd_eq_zero _ d (Subsingleton.elim _ _)]

end Optimlib.Examples.SOCSemismooth

#print axioms Optimlib.stronglySemismoothAt_max_zero
#print axioms Optimlib.stronglySemismoothAt_socProjection
#print axioms Optimlib.socProjectionDirectionalDeriv_quadratic
#print axioms Optimlib.socProjectionMixedCLM
#print axioms Optimlib.socProjectionMixedCLM_apply
#print axioms Optimlib.continuous_socProjectionMixedCLM
#print axioms Optimlib.socProjectionDirectionalDeriv_not_odd
#print axioms Optimlib.hasFDerivAt_socProjection_interior
#print axioms Optimlib.hasFDerivAt_socProjection_neg_interior
#print axioms Optimlib.hasFDerivAt_socProjection_middle
#print axioms Optimlib.differentiableAt_socProjection_iff
#print axioms Optimlib.socProjectionJacobianCases
#print axioms Optimlib.bJacobian_socProjection
#print axioms Optimlib.clarkeJacobian_socProjection
#print axioms Optimlib.bJacobian_socProjection_interior
#print axioms Optimlib.bJacobian_socProjection_neg_interior
#print axioms Optimlib.bJacobian_socProjection_middle
#print axioms Optimlib.bJacobian_socProjection_boundary
#print axioms Optimlib.bJacobian_socProjection_neg_boundary
#print axioms Optimlib.mem_bJacobian_socProjection_zero
#print axioms Optimlib.Examples.SOCSemismooth.QuadraticRemainder
#print axioms Optimlib.Examples.SOCSemismooth.interior
#print axioms Optimlib.Examples.SOCSemismooth.negative_interior
#print axioms Optimlib.Examples.SOCSemismooth.mixed
#print axioms Optimlib.Examples.SOCSemismooth.positive_boundary
#print axioms Optimlib.Examples.SOCSemismooth.negative_boundary
#print axioms Optimlib.Examples.SOCSemismooth.midpoint_not_bouligand
#print axioms Optimlib.Examples.SOCSemismooth.vertex_remainder
#print axioms Optimlib.Examples.SOCSemismooth.vertex_not_odd
#print axioms Optimlib.Examples.SOCSemismooth.vertex_transverse
#print axioms Optimlib.Examples.SOCSemismooth.ray_vertex
