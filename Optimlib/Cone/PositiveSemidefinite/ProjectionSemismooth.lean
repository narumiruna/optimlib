/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.SemismoothCalculus
public import Optimlib.Cone.PositiveSemidefinite.ProjectionRemainder
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Strong semismoothness of the positive semidefinite projection

The quadratic estimate for the absolute value passes from differentiability
points to limiting Jacobians and their convex hull. The projection is the
average of the identity and the absolute value. Off the kernel block its
Clarke Jacobians all have the same action in any orthogonal eigenframe.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

namespace Optimlib

open SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "S" => SymmetricMatrix ι
local notation "P" => coneProjection (positiveSemidefiniteCone ι)

/-- Strong semismoothness of the matrix absolute value at every real symmetric matrix. -/
theorem stronglySemismoothAt_spectralAbs (X : S) : StronglySemismoothAt spectralAbs X := by
  obtain ⟨C, hC, hb⟩ := spectralAbs_quadratic_remainder X
  refine StronglySemismoothAt.of_fderiv (locallyLipschitzAt_of_lipschitzWith
    lipschitzWith_spectralAbs X) (fun H => ⟨_, tendsto_spectralAbsDirectionalDeriv X H⟩)
    ⟨C, hC, Eventually.of_forall fun Y hY => ?_⟩
  exact hb Y ((differentiableAt_spectralAbs_iff_det_ne_zero Y).mp hY)

private theorem psdProjection_eq_half_add :
    P = fun X => (1 / 2 : ℝ) • (X + X.spectralAbs) := by
  funext X
  rw [coneProjection_positiveSemidefiniteCone_eq_posPart, spectralAbs_eq_two_smul_posPart_sub,
    add_comm, sub_add_cancel, smul_smul]
  norm_num

/-- The PSD projection is strongly semismooth even at singular matrices. -/
theorem stronglySemismoothAt_psdProjection (X : S) : StronglySemismoothAt P X := by
  have hi : StronglySemismoothAt id X := by
    refine stronglySemismoothAt_of_contDiffAt contDiffAt_id ?_
    rw [show fderiv ℝ (@id S) = fun _ => ContinuousLinearMap.id ℝ S from funext fun _ => fderiv_id]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const _) X
  rw [psdProjection_eq_half_add]
  exact (hi.add (stronglySemismoothAt_spectralAbs X)).const_smul _

omit [DecidableEq ι] in
private theorem hasDerivAt_matrix_line (X H : S) :
    HasDerivAt (fun t : ℝ => X + t • H) H 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const H).const_add X

/-- In the kernel block the derivative uses the positive part of the compressed
perturbation, not the positive parts of its individual entries. -/
theorem hasRightDerivative_psdProjection (X H : S) :
    HasRightDerivative P X H ((1 / 2 : ℝ) • (H + spectralAbsDirectionalDeriv X H)) := by
  rw [psdProjection_eq_half_add, hasRightDerivative_iff]
  exact ((hasDerivAt_matrix_line X H).hasDerivWithinAt.add
    (hasDerivWithinAt_spectralAbs X H)).const_smul (1 / 2 : ℝ)

private def frameMatrix (U : Matrix.unitaryGroup ι ℝ) : S →L[ℝ] Matrix ι ι ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => (inFrame U X).toMatrix
    map_add' := by intros; rw [map_add, toMatrix_add]
    map_smul' := by intros; rw [map_smul, toMatrix_smul, RingHom.id_apply] }

private theorem frameMatrix_square (U : Matrix.unitaryGroup ι ℝ) (X : S) :
    frameMatrix U X.spectralAbs * frameMatrix U X.spectralAbs =
      frameMatrix U X * frameMatrix U X := by
  change (inFrame U X.spectralAbs).toMatrix * (inFrame U X.spectralAbs).toMatrix = _
  rw [← spectralAbs_inFrame, spectralAbs_mul_self]
  rfl

/-- Differentiate the square identity in a fixed frame, which need not
be an eigenframe at the differentiability point. -/
private theorem psdProjection_deriv_equation (U : Matrix.unitaryGroup ι ℝ) (X H : S)
    (hX : DifferentiableAt ℝ P X) :
    let D := frameMatrix U ((2 : ℝ) • fderiv ℝ P X H - H)
    let A := frameMatrix U X.spectralAbs
    D * A + A * D = frameMatrix U H * frameMatrix U X + frameMatrix U X * frameMatrix U H := by
  have hp : HasDerivAt (fun t : ℝ => P (X + t • H)) (fderiv ℝ P X H) 0 :=
    hX.hasFDerivAt.hasLineDerivAt H
  have hl := hasDerivAt_matrix_line X H
  have hd : HasDerivAt (fun t : ℝ => (X + t • H).spectralAbs)
      ((2 : ℝ) • fderiv ℝ P X H - H) 0 := by
    simp only [spectralAbs_eq_two_smul_posPart_sub, ← coneProjection_positiveSemidefiniteCone_eq_posPart]
    exact (hp.const_smul (2 : ℝ)).sub hl
  have ha := (frameMatrix U).hasFDerivAt.comp_hasDerivAt 0 hd
  have hb := (frameMatrix U).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := (ha.mul ha).unique ((hb.mul hb).congr_of_eventuallyEq
    (Eventually.of_forall fun t => frameMatrix_square U (X + t • H)))
  simp only [Function.comp_apply, zero_smul, add_zero] at he
  exact he

variable {U : Matrix.unitaryGroup ι ℝ} {d : ι → ℝ} {X : SymmetricMatrix ι}
  {V : SymmetricMatrix ι →L[ℝ] SymmetricMatrix ι}

private theorem psdProjection_limit_equation (U : Matrix.unitaryGroup ι ℝ)
    (hV : V ∈ bJacobian P X) (H : S) :
    let D := frameMatrix U ((2 : ℝ) • V H - H)
    let A := frameMatrix U X.spectralAbs
    D * A + A * D = frameMatrix U H * frameMatrix U X + frameMatrix U X * frameMatrix U H := by
  obtain ⟨Y, hd, hY, hL⟩ := mem_bJacobian_iff.mp hV
  have hc : Continuous (fun W : S →L[ℝ] S => W H) :=
    continuous_id.clm_apply continuous_const
  have hD := ((frameMatrix U).continuous.tendsto _).comp
    ((((hc.tendsto _).comp hL).const_smul (2 : ℝ)).sub_const H)
  have hA := ((frameMatrix U).continuous.tendsto _).comp
    ((lipschitzWith_spectralAbs.continuous.tendsto _).comp hY)
  have hB := ((frameMatrix U).continuous.tendsto _).comp hY
  have hC := tendsto_const_nhds (f := atTop (α := ℕ)) (x := frameMatrix U H)
  exact tendsto_nhds_unique_of_eventuallyEq ((hD.mul hA).add (hA.mul hD))
    ((hC.mul hB).add (hB.mul hC))
    (Eventually.of_forall fun n => psdProjection_deriv_equation U (Y n) H (hd n))

private theorem inFrame_bJacobian_psdProjection (hU : (inFrame U X).toMatrix = diagonal d)
    (hV : V ∈ bJacobian P X) (H : S) (i j : ι) (h : d i ≠ 0 ∨ d j ≠ 0) :
    (inFrame U (V H)).toMatrix i j =
      ((1 + absDD (d i) (d j)) / 2) * (inFrame U H).toMatrix i j := by
  have he := psdProjection_limit_equation U hV H
  have he' := congrArg (fun M : Matrix ι ι ℝ => M i j) he
  have hf (A : S) : frameMatrix U A = (inFrame U A).toMatrix := rfl
  simp only [hf, hU, inFrame_spectralAbs hU, Matrix.add_apply, diagonal_mul, mul_diagonal,
    map_sub, map_smul, toMatrix_sub, toMatrix_smul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul] at he'
  have hp : 0 < |d i| + |d j| := by
    rcases h with hi | hj
    · exact add_pos_of_pos_of_nonneg (abs_pos.mpr hi) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hj)
  rw [absDD_eq h]
  field_simp
  linear_combination he'

/-- Every Clarke selection has the same divided-difference action outside
the zero-by-zero block, even in the presence of repeated eigenvalues. -/
theorem inFrame_clarkeJacobian_psdProjection (hU : (inFrame U X).toMatrix = diagonal d)
    (hV : V ∈ clarkeJacobian P X) (H : S) (i j : ι) (h : d i ≠ 0 ∨ d j ≠ 0) :
    (inFrame U (V H)).toMatrix i j =
      ((1 + absDD (d i) (d j)) / 2) * (inFrame U H).toMatrix i j := by
  let c := ((1 + absDD (d i) (d j)) / 2) * (inFrame U H).toMatrix i j
  let T := {W : S →L[ℝ] S | (inFrame U (W H)).toMatrix i j = c}
  have hc : Convex ℝ T := by
    intro A ha B hb a b _ _ hab
    change (inFrame U (A H)).toMatrix i j = c at ha
    change (inFrame U (B H)).toMatrix i j = c at hb
    change (inFrame U (a • A H + b • B H)).toMatrix i j = c
    rw [map_add, map_smul, map_smul, toMatrix_add,
      toMatrix_smul, toMatrix_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      smul_eq_mul, smul_eq_mul, ha, hb, ← add_mul, hab, one_mul]
  have hb : bJacobian P X ⊆ T := fun _ hW => inFrame_bJacobian_psdProjection hU hW H i j h
  have hsub : clarkeJacobian P X ⊆ T := convexHull_min hb hc
  exact hsub hV

end Optimlib
