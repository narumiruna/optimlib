/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.SemismoothNewton
public import Optimlib.Analysis.SemismoothCalculus
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Newton families for an affine term minus a composite

This form covers both a natural residual and a system with additional affine equations.
The matrices used for the iteration need not belong to the Jacobian of the residual.
We prove semismoothness of the map separately from the family estimates.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- An affine system with a correction `P (g x)` inserted by `B`. -/
noncomputable def affineResidual (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D)
    (P : H → H) (g : D → H) (x : D) : D :=
  L x + c - B (P (g x))

/-- Use an outer linearization `V` at the current input and the derivative of `g`. -/
noncomputable def affineResidualFamily (L : D →L[ℝ] D) (B : H →L[ℝ] D)
    (J : H → Set (H →L[ℝ] H)) (g : D → H) (x : D) : Set (D →L[ℝ] D) :=
  (fun V : H →L[ℝ] H => L - B.comp (V.comp (fderiv ℝ g x))) '' J (g x)

variable {L : D →L[ℝ] D} {c : D} {B : H →L[ℝ] D} {P : H → H} {g : D → H}
  {J : H → Set (H →L[ℝ] H)} {p : D}

private theorem affineResidual_bound (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D)
    (P : H → H) (g : D → H) (p x : D) (V : H →L[ℝ] H) :
    ‖affineResidual L c B P g x - affineResidual L c B P g p -
      (L - B.comp (V.comp (fderiv ℝ g x))) (x - p)‖ ≤
      ‖B‖ * ‖P (g x) - P (g p) - V (fderiv ℝ g x (x - p))‖ := by
  refine le_trans (le_of_eq ?_) (B.le_opNorm _)
  rw [← norm_neg (B _)]
  congr 1
  change L x + c - B (P (g x)) - (L p + c - B (P (g p))) -
    (L (x - p) - B (V (fderiv ℝ g x (x - p)))) = _
  rw [map_sub L, map_sub B, map_sub B]
  abel

/-- Uniform first-order estimate for every choice from the outer subfamily `J`. -/
theorem SemismoothAt.affineResidual_remainder (hP : SemismoothAt P (g p))
    (hg : ContDiffAt ℝ 1 g p) (hs : ∀ z, J z ⊆ clarkeJacobian P z)
    (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝 p, ∀ A ∈ affineResidualFamily L B J g x,
      ‖affineResidual L c B P g x - affineResidual L c B P g p - A (x - p)‖ ≤ ε * ‖x - p‖ := by
  intro ε hε
  let δ := ε / (‖B‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hP.comp_remainder hg δ hδ] with x hx A hA
  obtain ⟨V, hV, rfl⟩ := hA
  refine (affineResidual_bound L c B P g p x V).trans ?_
  refine (mul_le_mul_of_nonneg_left (hx V (hs _ hV)) (norm_nonneg B)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (lt_add_one _).le hδ.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))) (norm_nonneg _)

/-- Uniform quadratic estimate when the derivative of `g` is locally Lipschitz. -/
theorem StronglySemismoothAt.affineResidual_remainder (hP : StronglySemismoothAt P (g p))
    (hg : ContDiffAt ℝ 1 g p) (hl : LocallyLipschitzAt (fderiv ℝ g) p)
    (hs : ∀ z, J z ⊆ clarkeJacobian P z) (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 p, ∀ A ∈ affineResidualFamily L B J g x,
      ‖affineResidual L c B P g x - affineResidual L c B P g p - A (x - p)‖ ≤ C * ‖x - p‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := hP.comp_remainder hg hl
  refine ⟨‖B‖ * C + 1, by positivity, ?_⟩
  filter_upwards [h] with x hx A hA
  obtain ⟨V, hV, rfl⟩ := hA
  refine (affineResidual_bound L c B P g p x V).trans ?_
  refine (mul_le_mul_of_nonneg_left (hx V (hs _ hV)) (norm_nonneg B)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (sq_nonneg _)

variable [FiniteDimensional ℝ H]

/-- Nonemptiness, boundedness and closed graph pass to the residual family. -/
theorem IsNewtonFamilyAt.affineResidualFamily (hJ : IsNewtonFamilyAt J (g p))
    (hg : ContDiffAt ℝ 1 g p) (L : D →L[ℝ] D) (B : H →L[ℝ] D) :
    IsNewtonFamilyAt (affineResidualFamily L B J g) p := by
  apply hJ.image (A := fun x V => L - B.comp (V.comp (fderiv ℝ g x))) hg.continuousAt
  intro V _
  have hd : ContinuousAt (fun z : D × (H →L[ℝ] H) => fderiv ℝ g z.1) (p, V) :=
    (hg.continuousAt_fderiv one_ne_zero).comp (f := Prod.fst) continuousAt_fst
  exact continuousAt_const.sub (continuousAt_const.clm_comp (continuousAt_snd.clm_comp hd))

variable [FiniteDimensional ℝ D]

/-- Semismoothness for the actual Clarke Jacobian of the entire residual. -/
theorem SemismoothAt.affineResidual (hP : SemismoothAt P (g p)) (hg : ContDiffAt ℝ 1 g p)
    (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D) : SemismoothAt (affineResidual L c B P g) p := by
  have h : ContDiffAt ℝ 1 (fun x => L x + c) p := L.contDiff.contDiffAt.add contDiffAt_const
  unfold Optimlib.affineResidual
  simp only [sub_eq_add_neg]
  exact (semismoothAt_of_contDiffAt h).linearCombination (hP.comp_contDiffAt hg)
    (ContinuousLinearMap.id ℝ D) (-B)

/-- Strong semismoothness for the actual Clarke Jacobian of the entire residual. -/
theorem StronglySemismoothAt.affineResidual (hP : StronglySemismoothAt P (g p))
    (hg : ContDiffAt ℝ 1 g p) (hl : LocallyLipschitzAt (fderiv ℝ g) p)
    (L : D →L[ℝ] D) (c : D) (B : H →L[ℝ] D) :
    StronglySemismoothAt (affineResidual L c B P g) p := by
  have h : ContDiffAt ℝ 1 (fun x => L x + c) p := L.contDiff.contDiffAt.add contDiffAt_const
  have hd : fderiv ℝ (fun x => L x + c) = fun _ => L := by
    funext x
    rw [fderiv_add_const, L.fderiv]
  have ha := stronglySemismoothAt_of_contDiffAt h (by
    rw [hd]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const L) p)
  unfold Optimlib.affineResidual
  simp only [sub_eq_add_neg]
  exact ha.linearCombination (hP.comp_contDiffAt hg hl) (ContinuousLinearMap.id ℝ D) (-B)

/-- Superlinear Newton convergence under regularity only for the chosen outer family. -/
theorem affineResidual_newton_local (hp : affineResidual L c B P g p = 0)
    (hP : SemismoothAt P (g p)) (hg : ContDiffAt ℝ 1 g p)
    (hJ : IsNewtonFamilyAt J (g p)) (hs : ∀ z, J z ⊆ clarkeJacobian P z)
    (hi : ∀ V ∈ J (g p), (L - B.comp (V.comp (fderiv ℝ g p))).IsInvertible) :
    ∃ r, SemismoothNewtonBall (affineResidual L c B P g) (affineResidualFamily L B J g) p r := by
  refine semismoothNewton_local hp (hJ.affineResidualFamily hg L B) ?_
    (hP.affineResidual_remainder hg hs L c B)
  rintro _ ⟨V, hV, rfl⟩
  exact hi V hV

/-- Quadratic Newton convergence with the same admissible choices. -/
theorem affineResidual_newton_local_quadratic (hp : affineResidual L c B P g p = 0)
    (hP : StronglySemismoothAt P (g p)) (hg : ContDiffAt ℝ 1 g p)
    (hl : LocallyLipschitzAt (fderiv ℝ g) p) (hJ : IsNewtonFamilyAt J (g p))
    (hs : ∀ z, J z ⊆ clarkeJacobian P z)
    (hi : ∀ V ∈ J (g p), (L - B.comp (V.comp (fderiv ℝ g p))).IsInvertible) :
    ∃ r C, SemismoothNewtonQuadraticBall (affineResidual L c B P g)
      (affineResidualFamily L B J g) p r C := by
  refine semismoothNewton_local_quadratic hp (hJ.affineResidualFamily hg L B) ?_
    (hP.affineResidual_remainder hg hl hs L c B)
  rintro _ ⟨V, hV, rfl⟩
  exact hi V hV

end Optimlib
