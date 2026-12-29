/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Complementarity.SemismoothResidualFamily
public import Optimlib.Complementarity.Problem
public import Optimlib.Cone.PositiveSemidefinite.Jordan
public import Optimlib.Variational.NaturalResidual
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Semismooth Newton iteration for the natural residual

Positive steps identify roots with complementary pairs. The local estimates apply to any
fixed step, and to either Bouligand or Clarke choices at the projection input. They do not
require a chain rule identifying the chosen matrices with the Jacobian of the residual.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped Topology NNReal

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {t : ℝ}

/-- For a positive step, the residual equation is equivalent to cone complementarity. -/
theorem naturalResidual_cone_eq_zero_iff [CompleteSpace H] (K : ProperCone ℝ H)
    (ht : 0 < t) (F : H → H) (x : H) :
    naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex F t x = 0 ↔
      (x, F x) ∈ coneComplementaritySet K := by
  exact (naturalResidual_eq_zero_iff (C := K) ⟨0, K.zero_mem⟩ K.isClosed K.convex ht F x).trans
    (isVISolution_iff_mem_coneComplementaritySet K F x)

/-- The positive-step natural residual equation for the second-order cone. -/
theorem naturalResidual_soc_eq_zero_iff [CompleteSpace H] (ht : 0 < t)
    (F : WithLp 2 (ℝ × H) → WithLp 2 (ℝ × H)) (x : WithLp 2 (ℝ × H)) :
    naturalResidual ⟨0, (secondOrderCone H).zero_mem⟩ (secondOrderCone H).isClosed
      (secondOrderCone H).convex F t x = 0 ↔ (x, F x) ∈ socComplementaritySet H := by
  rw [naturalResidual_cone_eq_zero_iff _ ht, coneComplementaritySet_secondOrderCone]

/-- SDCP requires positivity of both matrices as well as a zero matrix product. -/
theorem naturalResidual_psd_eq_zero_iff {ι : Type*} [Fintype ι] (ht : 0 < t)
    (F : SymmetricMatrix ι → SymmetricMatrix ι) (X : SymmetricMatrix ι) :
    naturalResidual ⟨0, (positiveSemidefiniteCone ι).zero_mem⟩ (positiveSemidefiniteCone ι).isClosed
      (positiveSemidefiniteCone ι).convex F t X = 0 ↔
      X.toMatrix.PosSemidef ∧ (F X).toMatrix.PosSemidef ∧ X.toMatrix * (F X).toMatrix = 0 := by
  rw [naturalResidual_cone_eq_zero_iff _ ht, mem_coneComplementaritySet_iff,
    innerDual_positiveSemidefiniteCone, ← mem_positiveSemidefiniteCone,
    ← mem_positiveSemidefiniteCone]
  exact and_congr_right fun hX => and_congr_right fun hF =>
    SymmetricMatrix.inner_eq_zero_iff_mul_eq_zero hX hF

variable {J : H → Set (H →L[ℝ] H)} {F : H → H} {p : H}

local notation "Iₗ" => ContinuousLinearMap.id ℝ H

/-- Matrices for the residual formed from the outer family at `x - t • F x`. -/
noncomputable def naturalResidualFamily (J : H → Set (H →L[ℝ] H)) (F : H → H)
    (t : ℝ) (x : H) : Set (H →L[ℝ] H) :=
  (fun V : H →L[ℝ] H => Iₗ - V.comp (Iₗ - t • fderiv ℝ F x)) '' J (x - t • F x)

private theorem input_derivative {x : H} (h : DifferentiableAt ℝ F x) (t : ℝ) :
    fderiv ℝ (fun y => y - t • F y) x = Iₗ - t • fderiv ℝ F x :=
  ((hasFDerivAt_id x).sub (h.hasFDerivAt.const_smul t)).fderiv

private theorem input_lipschitz (hF : ContDiffAt ℝ 1 F p)
    (hl : LocallyLipschitzAt (fderiv ℝ F) p) (t : ℝ) :
    LocallyLipschitzAt (fderiv ℝ (fun y => y - t • F y)) p := by
  obtain ⟨K, s, hs, hk⟩ := hl
  refine ⟨‖t‖₊ * K, _, inter_mem hs (hF.eventually (by simp)),
    LipschitzOnWith.of_dist_le_mul ?_⟩
  rintro x ⟨hx, hdx⟩ y ⟨hy, hdy⟩
  rw [input_derivative (hdx.differentiableAt one_ne_zero),
    input_derivative (hdy.differentiableAt one_ne_zero), dist_sub_left, dist_smul₀,
    NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hk.dist_le_mul x hx y hy) (norm_nonneg _)

variable [FiniteDimensional ℝ H]

/-- The selected matrices are nonempty nearby, locally bounded and closed at the base point. -/
theorem IsNewtonFamilyAt.naturalResidualFamily (hJ : IsNewtonFamilyAt J (p - t • F p))
    (hF : ContDiffAt ℝ 1 F p) : IsNewtonFamilyAt (naturalResidualFamily J F t) p := by
  apply hJ.image (g := fun x => x - t • F x)
    (A := fun x V => Iₗ - V.comp (Iₗ - t • fderiv ℝ F x))
    (continuousAt_id.sub (hF.continuousAt.const_smul t))
  intro V _
  have hd : ContinuousAt (fun z : H × (H →L[ℝ] H) => fderiv ℝ F z.1) (p, V) :=
    (hF.continuousAt_fderiv one_ne_zero).comp (f := Prod.fst) continuousAt_fst
  exact continuousAt_const.sub (continuousAt_snd.clm_comp
    (continuousAt_const.sub (hd.const_smul t)))

omit [FiniteDimensional ℝ H] in
private theorem invertible_family
    (hi : ∀ V ∈ J (p - t • F p), (Iₗ - V.comp (Iₗ - t • fderiv ℝ F p)).IsInvertible) :
    ∀ A ∈ naturalResidualFamily J F t p, A.IsInvertible := by
  rintro _ ⟨V, hV, rfl⟩
  exact hi V hV

/-- Root regularity for the chosen family gives uniform inverse bounds nearby. -/
theorem naturalResidualFamily_regular_near (hF : ContDiffAt ℝ 1 F p)
    (hJ : IsNewtonFamilyAt J (p - t • F p))
    (hi : ∀ V ∈ J (p - t • F p), (Iₗ - V.comp (Iₗ - t • fderiv ℝ F p)).IsInvertible) :
    ∃ r > 0, ∃ M > 0, ∀ x ∈ closedBall p r, (naturalResidualFamily J F t x).Nonempty ∧
      ∀ A ∈ naturalResidualFamily J F t x, A.IsInvertible ∧ ‖A.inverse‖ ≤ M :=
  newtonFamily_regular_near (hJ.naturalResidualFamily hF) (invertible_family hi)

section Projection

variable {C : Set H} {hne : C.Nonempty} {hcl : IsClosed C} {hc : Convex ℝ C}

/-- The natural residual itself is semismooth, independently of the selection family. -/
theorem semismoothAt_naturalResidual (hF : ContDiffAt ℝ 1 F p)
    (hP : SemismoothAt (metricProjection hne hcl hc) (p - t • F p)) :
    SemismoothAt (naturalResidual hne hcl hc F t) p := by
  have hg : ContDiffAt ℝ 1 (fun x => x - t • F x) p :=
    contDiffAt_id.sub (hF.const_smul t)
  exact (semismoothAt_of_contDiffAt contDiffAt_id).sub
    (hP.comp_contDiffAt (g := fun x => x - t • F x) hg)

/-- A locally Lipschitz derivative gives strong semismoothness of the actual residual. -/
theorem stronglySemismoothAt_naturalResidual (hF : ContDiffAt ℝ 1 F p)
    (hl : LocallyLipschitzAt (fderiv ℝ F) p)
    (hP : StronglySemismoothAt (metricProjection hne hcl hc) (p - t • F p)) :
    StronglySemismoothAt (naturalResidual hne hcl hc F t) p := by
  have hg : ContDiffAt ℝ 1 (fun x => x - t • F x) p :=
    contDiffAt_id.sub (hF.const_smul t)
  have hid : StronglySemismoothAt (id : H → H) p := by
    apply stronglySemismoothAt_of_contDiffAt contDiffAt_id
    rw [show fderiv ℝ (id : H → H) = fun _ => Iₗ from funext fun _ => fderiv_id]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const Iₗ) p
  exact hid.sub (hP.comp_contDiffAt (g := fun x => x - t • F x) hg (input_lipschitz hF hl t))

private theorem residual_error {x : H} (hd : DifferentiableAt ℝ F x)
    (V : H →L[ℝ] H) :
    ‖naturalResidual hne hcl hc F t x - naturalResidual hne hcl hc F t p -
      (Iₗ - V.comp (Iₗ - t • fderiv ℝ F x)) (x - p)‖ =
    ‖metricProjection hne hcl hc (x - t • F x) - metricProjection hne hcl hc (p - t • F p) -
      V (fderiv ℝ (fun y => y - t • F y) x (x - p))‖ := by
  rw [input_derivative hd, ← norm_neg (metricProjection _ _ _ _ - _ - _)]
  congr 1
  change x - metricProjection hne hcl hc _ - (p - metricProjection hne hcl hc _) -
    ((x - p) - V ((Iₗ - t • fderiv ℝ F x) (x - p))) = _
  abel

/-- The first-order residual estimate is uniform over all chosen Bouligand or Clarke matrices. -/
theorem naturalResidual_remainder (hF : ContDiffAt ℝ 1 F p)
    (hP : SemismoothAt (metricProjection hne hcl hc) (p - t • F p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (metricProjection hne hcl hc) z) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 p, ∀ A ∈ naturalResidualFamily J F t x,
      ‖naturalResidual hne hcl hc F t x - naturalResidual hne hcl hc F t p - A (x - p)‖ ≤
        ε * ‖x - p‖ := by
  intro ε hε
  have hg : ContDiffAt ℝ 1 (fun x => x - t • F x) p := contDiffAt_id.sub (hF.const_smul t)
  filter_upwards [hF.eventually (by simp),
    hP.comp_remainder (g := fun x => x - t • F x) hg ε hε] with x hd hx A hA
  obtain ⟨V, hV, rfl⟩ := hA
  rw [residual_error (hd.differentiableAt one_ne_zero)]
  exact hx V (hs _ hV)

/-- The quadratic estimate is also uniform over all the selected matrices. -/
theorem naturalResidual_quadratic_remainder (hF : ContDiffAt ℝ 1 F p)
    (hl : LocallyLipschitzAt (fderiv ℝ F) p)
    (hP : StronglySemismoothAt (metricProjection hne hcl hc) (p - t • F p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (metricProjection hne hcl hc) z) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ x in 𝓝 p, ∀ A ∈ naturalResidualFamily J F t x,
      ‖naturalResidual hne hcl hc F t x - naturalResidual hne hcl hc F t p - A (x - p)‖ ≤
        M * ‖x - p‖ ^ 2 := by
  have hg : ContDiffAt ℝ 1 (fun x => x - t • F x) p := contDiffAt_id.sub (hF.const_smul t)
  obtain ⟨M, hM, h⟩ := hP.comp_remainder (g := fun x => x - t • F x) hg (input_lipschitz hF hl t)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hF.eventually (by simp), h] with x hd hx A hA
  obtain ⟨V, hV, rfl⟩ := hA
  rw [residual_error (hd.differentiableAt one_ne_zero)]
  exact hx V (hs _ hV)

/-- Superlinear convergence from a `C¹` field, semismooth projection and root regularity. -/
theorem naturalResidual_newton_local (hp : naturalResidual hne hcl hc F t p = 0)
    (hF : ContDiffAt ℝ 1 F p) (hP : SemismoothAt (metricProjection hne hcl hc) (p - t • F p))
    (hJ : IsNewtonFamilyAt J (p - t • F p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (metricProjection hne hcl hc) z)
    (hi : ∀ V ∈ J (p - t • F p), (Iₗ - V.comp (Iₗ - t • fderiv ℝ F p)).IsInvertible) :
    ∃ r, SemismoothNewtonBall (naturalResidual hne hcl hc F t) (naturalResidualFamily J F t) p r :=
  semismoothNewton_local hp (hJ.naturalResidualFamily hF) (invertible_family hi)
    (naturalResidual_remainder hF hP hs)

/-- Quadratic convergence for `C¹,¹` fields and strongly semismooth projections. -/
theorem naturalResidual_newton_local_quadratic (hp : naturalResidual hne hcl hc F t p = 0)
    (hF : ContDiffAt ℝ 1 F p) (hl : LocallyLipschitzAt (fderiv ℝ F) p)
    (hP : StronglySemismoothAt (metricProjection hne hcl hc) (p - t • F p))
    (hJ : IsNewtonFamilyAt J (p - t • F p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (metricProjection hne hcl hc) z)
    (hi : ∀ V ∈ J (p - t • F p), (Iₗ - V.comp (Iₗ - t • fderiv ℝ F p)).IsInvertible) :
    ∃ r M, SemismoothNewtonQuadraticBall (naturalResidual hne hcl hc F t)
      (naturalResidualFamily J F t) p r M :=
  semismoothNewton_local_quadratic hp (hJ.naturalResidualFamily hF) (invertible_family hi)
    (naturalResidual_quadratic_remainder hF hl hP hs)

end Projection

variable {K : ProperCone ℝ H}

/-- A scaled displacement field has a constant derivative. At step one, root regularity
reduces to invertibility of `I - (1 - a) V` at the feasible point `p`. -/
theorem naturalResidual_scaled_newton_local_quadratic (a : ℝ) (hp : p ∈ K)
    (hP : StronglySemismoothAt (coneProjection K) p) (hJ : IsNewtonFamilyAt J p)
    (hs : ∀ z, J z ⊆ clarkeJacobian (coneProjection K) z)
    (hi : ∀ V ∈ J p, (Iₗ - (1 - a) • V).IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall
      (naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex (fun x => a • (x - p)) 1)
      (naturalResidualFamily J (fun x => a • (x - p)) 1) p r C := by
  have he : metricProjection ⟨0, K.zero_mem⟩ K.isClosed K.convex = coneProjection K :=
    funext (metricProjection_cone K)
  have hd : fderiv ℝ (fun x => a • (x - p)) = fun _ => a • Iₗ := by
    funext x
    exact (((hasFDerivAt_id x).sub_const p).const_smul a).fderiv
  apply naturalResidual_newton_local_quadratic
  · apply (naturalResidual_eq_zero_iff (C := K) ⟨0, K.zero_mem⟩ K.isClosed K.convex
      one_pos _ p).mpr
    exact ⟨hp, fun y _ => by simp⟩
  · exact (contDiffAt_id.sub contDiffAt_const).const_smul a
  · rw [hd]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const _) _
  · simpa only [he, sub_self, smul_zero, sub_zero] using hP
  · simpa only [sub_self, smul_zero, sub_zero] using hJ
  · rw [he]
    exact hs
  · rw [hd, sub_self, smul_zero, smul_zero, sub_zero, one_smul]
    intro V hV
    rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
    simpa only [sub_smul, one_smul] using hi V hV

/-- The squared-distance field yields `I + V`, not `I - V`, at step one. -/
theorem naturalResidual_double_newton_local_quadratic (hp : p ∈ K)
    (hP : StronglySemismoothAt (coneProjection K) p) (hJ : IsNewtonFamilyAt J p)
    (hs : ∀ z, J z ⊆ clarkeJacobian (coneProjection K) z)
    (hi : ∀ V ∈ J p, (Iₗ + V).IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall
      (naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex (fun x => (2 : ℝ) • (x - p)) 1)
      (naturalResidualFamily J (fun x => (2 : ℝ) • (x - p)) 1) p r C := by
  refine naturalResidual_scaled_newton_local_quadratic 2 hp hP hJ hs ?_
  simpa only [show (1 : ℝ) - 2 = -1 by norm_num, neg_one_smul, sub_neg_eq_add] using hi

end Optimlib
