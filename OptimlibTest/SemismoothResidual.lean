/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Complementarity at boundary points and a failed Jacobian product rule
-/

set_option autoImplicit false

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SemismoothResidual

section Half

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {K : ProperCone ℝ H} {p : H}

/-- Every projection selection has norm at most one, so `I - V / 2` is coercive. -/
theorem half_regular {V : H →L[ℝ] H} (hV : V ∈ clarkeJacobian (coneProjection K) p) :
    ‖V‖ ≤ 1 ∧ (ContinuousLinearMap.id ℝ H - (1 / 2 : ℝ) • V).IsInvertible := by
  have h : ‖V‖ ≤ 1 := clarkeJacobian_norm_le
    (lipschitzWith_coneProjection K).lipschitzOnWith univ_mem hV
  refine ⟨h, isInvertible_of_uniform_inner_pos (show (0 : ℝ) < 1 / 2 by norm_num) ?_⟩
  intro d
  have hb : ⟪V d, d⟫ ≤ ‖d‖ ^ 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by simpa using V.le_of_opNorm_le h d) (norm_nonneg _)
  change 1 / 2 * ‖d‖ ^ 2 ≤ ⟪d - (1 / 2 : ℝ) • V d, d⟫
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

/-- Strong semismoothness of the residual and quadratic rates for both selection rules. -/
def HalfStep (K : ProperCone ℝ H) (p : H) : Prop :=
  let F := fun x => (1 / 2 : ℝ) • (x - p)
  let R := naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex F 1
  let family := fun J => naturalResidualFamily J F 1
  StronglySemismoothAt R p ∧
    (∃ r C, SemismoothNewtonQuadraticBall R (family (bJacobian (coneProjection K))) p r C) ∧
    (∃ r C, SemismoothNewtonQuadraticBall R (family (clarkeJacobian (coneProjection K))) p r C)

theorem half_step (hp : p ∈ K) (hP : StronglySemismoothAt (coneProjection K) p) :
    HalfStep K p := by
  have hi : ∀ V ∈ clarkeJacobian (coneProjection K) p,
      (ContinuousLinearMap.id ℝ H - (1 - (1 / 2 : ℝ)) • V).IsInvertible := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact fun _ hV => (half_regular hV).2
  refine ⟨?_, naturalResidual_scaled_newton_local_quadratic _ hp hP hP.lipschitz.bJacobian_family
      (bJacobian_subset_clarkeJacobian _) (fun V hV => hi V (bJacobian_subset_clarkeJacobian _ _ hV)),
    naturalResidual_scaled_newton_local_quadratic _ hp hP hP.lipschitz.clarkeJacobian_family
      (fun _ => Subset.rfl) hi⟩
  apply stronglySemismoothAt_naturalResidual
  · exact (contDiffAt_id.sub contDiffAt_const).const_smul _
  · have hd : fderiv ℝ (fun x => (1 / 2 : ℝ) • (x - p)) =
        fun _ => (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ H := by
      funext x
      exact (((hasFDerivAt_id x).sub_const p).const_smul _).fderiv
    rw [hd]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const _) _
  · rw [funext (metricProjection_cone K), sub_self, smul_zero, smul_zero, sub_zero]
    exact hP

end Half

section SOC

local notation "K" => secondOrderCone ℝ
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → WithLp 2 (ℝ × ℝ))

/-- The field vanishes at the nonzero boundary point `(1,1)`. -/
theorem soc_half_step : HalfStep K (vec (1, 1)) :=
  half_step (by norm_num [mem_secondOrderCone]) (stronglySemismoothAt_socProjection _)

/-- A complementary pair with both components nonzero works at every positive step. -/
theorem soc_opposite_rays {t : ℝ} (ht : 0 < t) :
    naturalResidual (K).nonempty (K).isClosed (K).convex (fun _ => vec (1, -1)) t (vec (1, 1)) = 0 := by
  apply (naturalResidual_soc_eq_zero_iff ht _ _).mpr
  norm_num [socComplementaritySet, WithLp.prod_inner_apply]

/-- A zero step tests membership only and can miss nonzero pairing. -/
theorem soc_zero_step :
    naturalResidual (K).nonempty (K).isClosed (K).convex id 0 (vec (1, 1)) = 0 ∧
      (vec (1, 1), vec (1, 1)) ∉ socComplementaritySet ℝ := by
  constructor
  · rw [naturalResidual_cone, zero_smul, sub_zero, sub_eq_zero, eq_comm,
      coneProjection_eq_iff_inner_le_zero]
    norm_num [mem_secondOrderCone]
  · norm_num [socComplementaritySet, WithLp.prod_inner_apply]

end SOC

section PSD

open SymmetricMatrix

local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "X₁" => ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0])
local notation "X₂" => ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1])

/-- The projection input at the root is singular, with a nonzero positive eigenvalue. -/
theorem psd_half_step : HalfStep K X₁ := by
  apply half_step _ (stronglySemismoothAt_psdProjection _)
  norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]

/-- Two nonzero rank-one matrices meet the zero-product condition. -/
theorem psd_orthogonal_ranges {t : ℝ} (ht : 0 < t) :
    naturalResidual (K).nonempty (K).isClosed (K).convex (fun _ => X₂) t X₁ = 0 := by
  apply (naturalResidual_psd_eq_zero_iff ht _ _).mpr
  norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two, Matrix.diagonal_mul_diagonal]
  funext i
  fin_cases i <;> norm_num

end PSD

section Product

/-- The outer function is linear on the open fourth quadrant. -/
def outer (z : ℝ × ℝ) : ℝ := |z.1| - |z.2|

def diagonal : ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)

def sumMap : ℝ × ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

theorem outer_lipschitz : LipschitzWith (1 + 1) outer := by
  have hf : LipschitzWith 1 (@Prod.fst ℝ ℝ) := LipschitzWith.prod_fst
  have hs : LipschitzWith 1 (@Prod.snd ℝ ℝ) := LipschitzWith.prod_snd
  exact hf.norm.sub hs.norm

/-- Approach the origin along `(t,-t)` with `t > 0` to get the sum of the coordinates. -/
theorem sumMap_mem_bJacobian : sumMap ∈ bJacobian outer 0 := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hz : Tendsto (fun t : ℝ => (t, -t)) (𝓝[>] 0) (𝓝 (0 : ℝ × ℝ)) :=
    ht.prodMk_nhds (by simpa using ht.neg)
  apply mem_closure_of_tendsto (hz.prodMk_nhds tendsto_const_nhds)
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  apply sumMap.hasFDerivAt.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto (t, -t)).eventually_const_lt ht,
    (continuous_snd.tendsto (t, -t)).eventually_lt_const (neg_neg_of_pos ht)] with z hu hv
  change |z.1| - |z.2| = z.1 + z.2
  rw [abs_of_pos hu, abs_of_neg hv, sub_neg_eq_add]

/-- Along the diagonal the two absolute values cancel identically. -/
theorem diagonal_clarke : outer ∘ diagonal = (fun _ => 0) ∧
    clarkeJacobian (outer ∘ diagonal) 0 = {0} := by
  have h : outer ∘ diagonal = (fun _ => 0) := funext fun s => sub_self |s|
  refine ⟨h, ?_⟩
  rw [h]
  apply Subset.antisymm
  · apply clarkeJacobian_subset_of_eventually isClosed_singleton (convex_singleton _)
    exact .of_forall fun y _ => (hasFDerivAt_const 0 y).fderiv
  · exact singleton_subset_iff.mpr (bJacobian_subset_clarkeJacobian _ _
      (mem_bJacobian_of_hasFDerivAt (hasFDerivAt_const 0 0)))

/-- A genuine outer B selection times the smooth inner derivative has slope two,
but does not belong to the Clarke Jacobian of the composite. -/
theorem product_not_clarke :
    ∃ V ∈ clarkeJacobian outer (diagonal 0),
      V.comp (fderiv ℝ diagonal 0) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∧
      V.comp (fderiv ℝ diagonal 0) ∉ clarkeJacobian (outer ∘ diagonal) 0 := by
  rw [map_zero, diagonal.fderiv, diagonal_clarke.2]
  refine ⟨sumMap, bJacobian_subset_clarkeJacobian _ _ sumMap_mem_bJacobian, ?_, ?_⟩
  · exact ContinuousLinearMap.ext fun s => (two_smul ℝ s).symm
  · intro h
    have h' := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (mem_singleton_iff.mp h)
    change (1 : ℝ) + 1 = 0 at h'
    norm_num at h'

end Product

end Optimlib.Examples.SemismoothResidual

#print axioms Optimlib.affineResidual
#print axioms Optimlib.affineResidualFamily
#print axioms Optimlib.SemismoothAt.affineResidual_remainder
#print axioms Optimlib.StronglySemismoothAt.affineResidual_remainder
#print axioms Optimlib.IsNewtonFamilyAt.affineResidualFamily
#print axioms Optimlib.SemismoothAt.affineResidual
#print axioms Optimlib.StronglySemismoothAt.affineResidual
#print axioms Optimlib.affineResidual_newton_local
#print axioms Optimlib.affineResidual_newton_local_quadratic
#print axioms Optimlib.naturalResidual_cone_eq_zero_iff
#print axioms Optimlib.naturalResidual_soc_eq_zero_iff
#print axioms Optimlib.naturalResidual_psd_eq_zero_iff
#print axioms Optimlib.naturalResidualFamily
#print axioms Optimlib.IsNewtonFamilyAt.naturalResidualFamily
#print axioms Optimlib.naturalResidualFamily_regular_near
#print axioms Optimlib.semismoothAt_naturalResidual
#print axioms Optimlib.stronglySemismoothAt_naturalResidual
#print axioms Optimlib.naturalResidual_remainder
#print axioms Optimlib.naturalResidual_quadratic_remainder
#print axioms Optimlib.naturalResidual_newton_local
#print axioms Optimlib.naturalResidual_newton_local_quadratic
#print axioms Optimlib.naturalResidual_scaled_newton_local_quadratic
#print axioms Optimlib.naturalResidual_double_newton_local_quadratic
#print axioms Optimlib.Examples.SemismoothResidual.half_regular
#print axioms Optimlib.Examples.SemismoothResidual.HalfStep
#print axioms Optimlib.Examples.SemismoothResidual.half_step
#print axioms Optimlib.Examples.SemismoothResidual.soc_half_step
#print axioms Optimlib.Examples.SemismoothResidual.soc_opposite_rays
#print axioms Optimlib.Examples.SemismoothResidual.soc_zero_step
#print axioms Optimlib.Examples.SemismoothResidual.psd_half_step
#print axioms Optimlib.Examples.SemismoothResidual.psd_orthogonal_ranges
#print axioms Optimlib.Examples.SemismoothResidual.outer
#print axioms Optimlib.Examples.SemismoothResidual.diagonal
#print axioms Optimlib.Examples.SemismoothResidual.sumMap
#print axioms Optimlib.Examples.SemismoothResidual.outer_lipschitz
#print axioms Optimlib.Examples.SemismoothResidual.sumMap_mem_bJacobian
#print axioms Optimlib.Examples.SemismoothResidual.diagonal_clarke
#print axioms Optimlib.Examples.SemismoothResidual.product_not_clarke
