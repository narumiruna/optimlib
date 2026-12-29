/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.Semidefinite
public import Optimlib.Convex.LogDet
public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# Derivatives of the negative log determinant

Smoothness follows from the determinant polynomial. The directional derivative then
identifies the gradient, and differentiation of the inverse gives the Hessian.
Congruence by the inverse square root normalizes both the second and mixed third
forms, without assuming that the directions commute with the base point.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

noncomputable section

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {x : SymmetricMatrix ι}

/-- The determinant is a polynomial in the matrix entries; only the logarithm
requires the positive definite domain. -/
theorem contDiffAt_negLogDet (hx : x.toMatrix.PosDef) :
    ContDiffAt ℝ 3 negLogDet x := by
  have hd : ContDiffAt ℝ 3 (fun y : SymmetricMatrix ι => y.toMatrix.det) x := by
    simp only [Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => ?_)
    let e : SymmetricMatrix ι →ₗ[ℝ] ℝ := {
      toFun := fun y => y.toMatrix (σ i) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    exact e.toContinuousLinearMap.contDiff.contDiffAt
  exact (hd.log hx.det_pos.ne').neg

theorem gradient_negLogDet (hx : x.toMatrix.PosDef) :
    gradient negLogDet x = -ofMatrix _ x.isHermitian.inv := by
  apply ext_inner_right ℝ
  intro d
  have h := ((contDiffAt_negLogDet hx).differentiableAt (by simp)).hasGradientAt
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have h' : HasDerivAt (fun t : ℝ => (x + t • d).negLogDet) ⟪gradient negLogDet x, d⟫ 0 := by
    apply HasFDerivAt.comp_hasDerivAt (l := negLogDet)
      (l' := InnerProductSpace.toDual ℝ _ (gradient negLogDet x)) (f' := d) _ _ hl
    simpa using h.hasFDerivAt
  rw [inner_neg_left]
  exact h'.unique (hasDerivAt_neg_log_det hx d)

/-- The Hessian of `negLogDet` on the positive definite cone. -/
def logDetHessian (x : SymmetricMatrix ι) : SymmetricMatrix ι →L[ℝ] SymmetricMatrix ι :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => ofMatrix (x.toMatrix⁻¹ * d.toMatrix * x.toMatrix⁻¹) (by
      simpa only [x.isHermitian.inv.eq] using
        Matrix.isHermitian_conjTranspose_mul_mul x.toMatrix⁻¹ d.isHermitian)
    map_add' := by
      intro d u
      apply ext
      simp only [toMatrix_ofMatrix, toMatrix_add, Matrix.mul_add, Matrix.add_mul]
    map_smul' := by
      intro a d
      apply ext
      simp only [toMatrix_ofMatrix, toMatrix_smul, Matrix.mul_smul, Matrix.smul_mul,
        RingHom.id_apply] }

theorem toMatrix_logDetHessian (x d : SymmetricMatrix ι) :
    (x.logDetHessian d).toMatrix = x.toMatrix⁻¹ * d.toMatrix * x.toMatrix⁻¹ := rfl

private def matrixCLM : SymmetricMatrix ι →L[ℝ] Matrix ι ι ℝ :=
  (selfAdjoint.submodule ℝ (Matrix ι ι ℝ)).subtypeL

private theorem hasFDerivAt_matrixInv (hx : x.toMatrix.PosDef) :
    HasFDerivAt (fun y : SymmetricMatrix ι => y.toMatrix⁻¹)
      (-(matrixCLM.comp x.logDetHessian)) x := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) hx.isUnit.unit
  rw [← Ring.inverse_unit, IsUnit.unit_spec, ← Matrix.nonsing_inv_eq_ringInverse] at h
  have hf : (fun y : SymmetricMatrix ι => y.toMatrix⁻¹) = Ring.inverse ∘ matrixCLM := by
    funext y
    exact Matrix.nonsing_inv_eq_ringInverse _
  rw [hf]
  exact h.comp x matrixCLM.hasFDerivAt

theorem hasFDerivAt_gradient_negLogDet (hx : x.toMatrix.PosDef) :
    HasFDerivAt (gradient negLogDet) x.logDetHessian x := by
  have h : HasFDerivAt (fun y : SymmetricMatrix ι => -(ofMatrix _ y.isHermitian.inv))
      x.logDetHessian x := by
    have hd := (hasFDerivAt_matrixInv hx).neg
    rw [neg_neg] at hd
    -- The inclusion in the ambient matrix space preserves the Frobenius norm.
    apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
    apply Asymptotics.isLittleO_iff.mpr
    intro c hc
    have he := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hd) hc
    exact he
  apply h.congr_of_eventuallyEq
  filter_upwards [(isOpen_posDef ι).mem_nhds hx] with y hy using gradient_negLogDet hy

private theorem mul_invSqrt_twice (hx : x.toMatrix.PosDef) (a : Matrix ι ι ℝ) :
    a * x.invSqrt.toMatrix * x.invSqrt.toMatrix = a * x.toMatrix⁻¹ := by
  rw [Matrix.mul_assoc, invSqrt_mul_invSqrt hx]

/-- In normalized coordinates the Hessian bilinear form is the Frobenius pairing. -/
theorem inner_logDetHessian (hx : x.toMatrix.PosDef) (d u : SymmetricMatrix ι) :
    ⟪x.logDetHessian d, u⟫ = ⟪x.normalize d, x.normalize u⟫ := by
  rw [inner_eq_trace, inner_eq_trace, toMatrix_logDetHessian, toMatrix_normalize,
    toMatrix_normalize, Matrix.trace_mul_cycle']
  simp only [← Matrix.mul_assoc, mul_invSqrt_twice hx, invSqrt_mul_invSqrt hx]

private theorem trace_normalize_three (hx : x.toMatrix.PosDef) (d u : SymmetricMatrix ι) :
    ((x.normalize d).toMatrix * (x.normalize u).toMatrix * (x.normalize u).toMatrix).trace =
      ((x.logDetHessian d).toMatrix * u.toMatrix * (x.toMatrix⁻¹ * u.toMatrix)).trace := by
  rw [toMatrix_logDetHessian, toMatrix_normalize, toMatrix_normalize, Matrix.trace_mul_cycle']
  simp only [← Matrix.mul_assoc, mul_invSqrt_twice hx, invSqrt_mul_invSqrt hx]

/-- The mixed third derivative is `-2 tr(D U²)` in normalized coordinates. -/
theorem hasDerivAt_inner_logDetHessian (hx : x.toMatrix.PosDef) (d u : SymmetricMatrix ι) :
    HasDerivAt (fun t : ℝ => ⟪(x + t • d).logDetHessian u, u⟫)
      (-2 * ((x.normalize d).toMatrix * (x.normalize u).toMatrix *
        (x.normalize u).toMatrix).trace) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have hi : HasDerivAt (fun t : ℝ => (x + t • d).toMatrix⁻¹)
      (-(x.logDetHessian d).toMatrix) 0 := by
    have hp : (x + (0 : ℝ) • d).toMatrix.PosDef := by simpa
    simpa only [zero_smul, add_zero] using!
      (hasFDerivAt_matrixInv hp).comp_hasDerivAt 0 hl
  have hu := hi.mul_const u.toMatrix
  have ht := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    0 (hu.fun_mul hu)
  rw [trace_normalize_three hx]
  convert ht using 1
  · funext t
    rw [inner_eq_trace, toMatrix_logDetHessian, Matrix.mul_assoc _ (x + t • d).toMatrix⁻¹]
    rfl
  · let a := x.toMatrix⁻¹ * u.toMatrix
    let b := (x.logDetHessian d).toMatrix * u.toMatrix
    simp only [zero_smul, add_zero, neg_mul]
    change -(2 * (b * a).trace) = (-(b * a) + a * -b).trace
    rw [Matrix.trace_add, Matrix.trace_mul_comm a, neg_mul, Matrix.trace_neg]
    ring

end Optimlib.SymmetricMatrix
