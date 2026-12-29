/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Complementarity.Problem
public import Optimlib.Complementarity.SemismoothResidualFamily
public import Optimlib.Cone.PositiveSemidefinite.ConicProgram
public import Optimlib.Variational.NaturalResidual
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Semismooth Newton systems for conic KKT conditions

Use `G = gradient f` for `x ∈ K`, `A x = b`, with slack `G x - A.adjoint y`.
The product carries the maximum norm. The chosen block matrices use projection
linearizations, not a chain-rule equality for the Jacobian of the system.
Convergence to a KKT root is separate from the linear SDP optimality certificate.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] {K : ProperCone ℝ X}
  {A : X →L[ℝ] Y} {b : Y} {G : X → X} {t : ℝ} {p : X × Y}
  {J : X → Set (X →L[ℝ] X)}

section System

variable [CompleteSpace X] [CompleteSpace Y]

/-- The point projected in the first KKT equation. -/
noncomputable def coneKKTInput (A : X →L[ℝ] Y) (G : X → X) (t : ℝ) (p : X × Y) : X :=
  p.1 - t • (G p.1 - A.adjoint p.2)

/-- The natural residual at a fixed multiplier, paired with the equality residual. -/
noncomputable def coneKKTResidual (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y)
    (G : X → X) (t : ℝ) (p : X × Y) : X × Y :=
  (naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex (fun z => G z - A.adjoint p.2) t p.1,
    A p.1 - b)

/-- Positive steps characterize feasibility, positive-dual slack and complementarity.
No convexity of the objective or self-duality of the cone is required. -/
theorem coneKKTResidual_eq_zero_iff (ht : 0 < t) :
    coneKKTResidual K A b G t p = 0 ↔
      p.1 ∈ conicFeasible K A b ∧ p.2 ∈ conicDualFeasible K A (G p.1) ∧
        ⟪p.1, G p.1 - A.adjoint p.2⟫ = 0 := by
  have hvi := (naturalResidual_eq_zero_iff ⟨0, K.zero_mem⟩ K.isClosed K.convex ht
    (fun z => G z - A.adjoint p.2) p.1).trans (isVISolution_iff_mem_coneComplementaritySet K _ _)
  rw [coneKKTResidual, Prod.mk_eq_zero, hvi, mem_coneComplementaritySet_iff, sub_eq_zero]
  exact ⟨fun ⟨⟨hx, hs, ho⟩, he⟩ => ⟨⟨he, hx⟩, hs, ho⟩,
    fun ⟨⟨he, hx⟩, hs, ho⟩ => ⟨⟨hx, hs, ho⟩, he⟩⟩

local notation "P" => ContinuousLinearMap.fst ℝ X Y
local notation "Q" => ContinuousLinearMap.snd ℝ X Y
local notation "B" => ContinuousLinearMap.inl ℝ X Y

/-- Linearization of the projection input for a derivative `H` of the gradient. -/
noncomputable def coneKKTInputDeriv (A : X →L[ℝ] Y) (H : X →L[ℝ] X) (t : ℝ) : X × Y →L[ℝ] X :=
  P - t • (H.comp P - A.adjoint.comp Q)

/-- The input derivative uses the adjoint with the same sign as the dual slack. -/
theorem fderiv_coneKKTInput (hG : DifferentiableAt ℝ G p.1) :
    fderiv ℝ (coneKKTInput A G t) p = coneKKTInputDeriv A (fderiv ℝ G p.1) t := by
  have hd := hG.hasFDerivAt.comp (f := P) p (P).hasFDerivAt
  exact ((P).hasFDerivAt.fun_sub ((hd.fun_sub (A.adjoint.comp Q).hasFDerivAt).const_smul t)).fderiv

/-- A Newton matrix built from a projection matrix `V` and a gradient derivative `H`. -/
noncomputable def coneKKTMatrix (A : X →L[ℝ] Y) (H : X →L[ℝ] X) (t : ℝ) (V : X →L[ℝ] X) :
    X × Y →L[ℝ] X × Y :=
  (P).prod (A.comp P) - (B).comp (V.comp (coneKKTInputDeriv A H t))

/-- Action of the two block rows on a primal and multiplier direction. -/
@[simp] theorem coneKKTMatrix_apply (A : X →L[ℝ] Y) (H : X →L[ℝ] X) (t : ℝ) (V : X →L[ℝ] X)
    (d : X × Y) : coneKKTMatrix A H t V d =
      (d.1 - V (d.1 - t • (H d.1 - A.adjoint d.2)), A d.1) := by
  exact Prod.ext rfl (sub_zero _)

/-- Insert any member of `J` at the projection input into the first block row. -/
noncomputable def coneKKTFamily (J : X → Set (X →L[ℝ] X)) (A : X →L[ℝ] Y) (G : X → X)
    (t : ℝ) (p : X × Y) : Set (X × Y →L[ℝ] X × Y) :=
  affineResidualFamily ((P).prod (A.comp P)) B J (coneKKTInput A G t) p

/-- At differentiability points the entire chosen family has the stated block form. -/
theorem coneKKTFamily_eq (hG : DifferentiableAt ℝ G p.1) :
    coneKKTFamily J A G t p = coneKKTMatrix A (fderiv ℝ G p.1) t '' J (coneKKTInput A G t p) := by
  rw [coneKKTFamily, affineResidualFamily, fderiv_coneKKTInput hG]
  rfl

private theorem coneKKTResidual_eq_affine :
    coneKKTResidual K A b G t = affineResidual ((P).prod (A.comp P)) (0, -b) B
      (coneProjection K) (coneKKTInput A G t) := by
  funext z
  rw [coneKKTResidual, naturalResidual_cone]
  change (z.1 - coneProjection K (coneKKTInput A G t z), A z.1 - b) =
    (z.1 + 0 - coneProjection K (coneKKTInput A G t z), A z.1 + -b - 0)
  rw [add_zero, sub_zero, sub_eq_add_neg (A z.1)]

private theorem contDiffAt_coneKKTInput (hG : ContDiffAt ℝ 1 G p.1) :
    ContDiffAt ℝ 1 (coneKKTInput A G t) p :=
  contDiffAt_fst.sub (((hG.comp p contDiffAt_fst).sub
    (A.adjoint.comp Q).contDiff.contDiffAt).const_smul t)

private theorem locallyLipschitzAt_fderiv_coneKKTInput (hG : ContDiffAt ℝ 1 G p.1)
    (hl : LocallyLipschitzAt (fderiv ℝ G) p.1) :
    LocallyLipschitzAt (fderiv ℝ (coneKKTInput A G t)) p := by
  have hD : ContDiffAt ℝ 1 (fun H => coneKKTInputDeriv A H t) (fderiv ℝ G p.1) :=
    contDiffAt_const.sub (((contDiffAt_id.clm_comp contDiffAt_const).sub
      contDiffAt_const).const_smul t)
  have hf := hl.comp (locallyLipschitzAt_of_lipschitzWith LipschitzWith.prod_fst p)
  have hL : LocallyLipschitzAt (fun H => coneKKTInputDeriv A H t) (fderiv ℝ G p.1) :=
    hD.exists_lipschitzOnWith
  obtain ⟨L, s, hs, hLs⟩ := hL.comp (g := fderiv ℝ G ∘ Prod.fst) (x := p) hf
  have hd : ∀ᶠ z in 𝓝 p, DifferentiableAt ℝ G z.1 :=
    continuousAt_fst.tendsto.eventually ((hG.eventually (by simp)).mono fun _ h =>
      h.differentiableAt_one)
  refine ⟨L, _, inter_mem hs hd, ?_⟩
  intro u hu v hv
  rw [fderiv_coneKKTInput hu.2, fderiv_coneKKTInput hv.2]
  exact hLs hu.1 hv.1

end System

section Newton

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Semismoothness for the actual Jacobian of the KKT system with a `C¹` gradient. -/
theorem SemismoothAt.coneKKTResidual (hP : SemismoothAt (coneProjection K) (coneKKTInput A G t p))
    (hG : ContDiffAt ℝ 1 G p.1) (b : Y) : SemismoothAt (coneKKTResidual K A b G t) p := by
  rw [coneKKTResidual_eq_affine]
  exact hP.affineResidual (contDiffAt_coneKKTInput hG) _ _ _

/-- Strong semismoothness for the actual Jacobian with a locally Lipschitz Hessian. -/
theorem StronglySemismoothAt.coneKKTResidual
    (hP : StronglySemismoothAt (coneProjection K) (coneKKTInput A G t p))
    (hG : ContDiffAt ℝ 1 G p.1) (hl : LocallyLipschitzAt (fderiv ℝ G) p.1) (b : Y) :
    StronglySemismoothAt (coneKKTResidual K A b G t) p := by
  rw [coneKKTResidual_eq_affine]
  exact hP.affineResidual (contDiffAt_coneKKTInput hG)
    (locallyLipschitzAt_fderiv_coneKKTInput hG hl) _ _ _

/-- Superlinear convergence for all selections from the specified family, for example
Bouligand or Clarke matrices of the projection. Only the selected family must be regular. -/
theorem coneKKT_newton_local (hp : coneKKTResidual K A b G t p = 0)
    (hP : SemismoothAt (coneProjection K) (coneKKTInput A G t p))
    (hG : ContDiffAt ℝ 1 G p.1) (hJ : IsNewtonFamilyAt J (coneKKTInput A G t p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (coneProjection K) z)
    (hi : ∀ V ∈ J (coneKKTInput A G t p), (coneKKTMatrix A (fderiv ℝ G p.1) t V).IsInvertible) :
    ∃ r, SemismoothNewtonBall (coneKKTResidual K A b G t) (coneKKTFamily J A G t) p r := by
  rw [coneKKTResidual_eq_affine] at hp ⊢
  refine affineResidual_newton_local hp hP (contDiffAt_coneKKTInput hG) hJ hs ?_
  rw [fderiv_coneKKTInput hG.differentiableAt_one]
  exact hi

/-- The same regularity gives a uniform quadratic estimate with a `C¹,¹` gradient
and a strongly semismooth projection at the root's input. -/
theorem coneKKT_newton_local_quadratic (hp : coneKKTResidual K A b G t p = 0)
    (hP : StronglySemismoothAt (coneProjection K) (coneKKTInput A G t p))
    (hG : ContDiffAt ℝ 1 G p.1) (hl : LocallyLipschitzAt (fderiv ℝ G) p.1)
    (hJ : IsNewtonFamilyAt J (coneKKTInput A G t p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (coneProjection K) z)
    (hi : ∀ V ∈ J (coneKKTInput A G t p), (coneKKTMatrix A (fderiv ℝ G p.1) t V).IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall (coneKKTResidual K A b G t)
      (coneKKTFamily J A G t) p r C := by
  rw [coneKKTResidual_eq_affine] at hp ⊢
  refine affineResidual_newton_local_quadratic hp hP (contDiffAt_coneKKTInput hG)
    (locallyLipschitzAt_fderiv_coneKKTInput hG hl) hJ hs ?_
  rw [fderiv_coneKKTInput hG.differentiableAt_one]
  exact hi

/-- The Hessian vanishes for a linear objective, including in trace form. -/
theorem linearConeKKT_newton_local_quadratic {c : X}
    (hp : coneKKTResidual K A b (fun _ => c) t p = 0)
    (hP : StronglySemismoothAt (coneProjection K) (coneKKTInput A (fun _ => c) t p))
    (hJ : IsNewtonFamilyAt J (coneKKTInput A (fun _ => c) t p))
    (hs : ∀ z, J z ⊆ clarkeJacobian (coneProjection K) z)
    (hi : ∀ V ∈ J (coneKKTInput A (fun _ => c) t p), (coneKKTMatrix A 0 t V).IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall (coneKKTResidual K A b (fun _ => c) t)
      (coneKKTFamily J A (fun _ => c) t) p r C := by
  refine coneKKT_newton_local_quadratic hp hP contDiffAt_const ?_ hJ hs ?_
  · rw [fderiv_fun_const]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const _) _
  · rwa [fderiv_fun_const]

end Newton

section SDP

variable {ι : Type*} [Fintype ι] [CompleteSpace Y] {A : SymmetricMatrix ι →L[ℝ] Y}
  {c x : SymmetricMatrix ι} {y : Y}

/-- In a linear SDP the scalar complementarity equation is equivalent to a zero matrix product. -/
theorem sdpKKTResidual_eq_zero_iff (ht : 0 < t) :
    coneKKTResidual (positiveSemidefiniteCone ι) A b (fun _ => c) t (x, y) = 0 ↔
      x ∈ conicFeasible (positiveSemidefiniteCone ι) A b ∧
      y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c ∧
      x.toMatrix * (c - A.adjoint y).toMatrix = 0 := by
  rw [coneKKTResidual_eq_zero_iff ht, SymmetricMatrix.inner_eq_trace]
  exact and_congr_right fun hx => and_congr_right fun hy =>
    trace_mul_eq_zero_iff_of_posSemidef hx.2 (mem_sdpDualFeasible_iff.mp hy)

/-- A linear SDP root certifies primal and dual optimality without any Newton regularity. -/
theorem sdp_optimal_of_coneKKTResidual_eq_zero (ht : 0 < t)
    (hp : coneKKTResidual (positiveSemidefiniteCone ι) A b (fun _ => c) t (x, y) = 0) :
    x ∈ minimizers (fun z => (c.toMatrix * z.toMatrix).trace)
      (conicFeasible (positiveSemidefiniteCone ι) A b) ∧
    y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible (positiveSemidefiniteCone ι) A c) := by
  obtain ⟨hx, hy, hm⟩ := (sdpKKTResidual_eq_zero_iff ht).mp hp
  exact sdp_optimal_of_mul_eq_zero hx hy hm

end SDP

end Optimlib
