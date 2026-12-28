/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.ConicProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Logarithmic barrier for semidefinite programs

For `A X = b`, the barrier is finite exactly at positive definite matrices.
Its directional derivative identifies the central slack `C - A* y = μ X⁻¹`.
The resulting gap is a certificate at one point, not a convergence bound.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Matrix RealInnerProductSpace Topology

namespace Optimlib

variable {ι : Type*} [Fintype ι] {x : SymmetricMatrix ι}

/-- Positive definiteness is open among symmetric matrices. It suffices to test the
quadratic form on the compact unit sphere. -/
theorem isOpen_posDef (ι : Type*) [Fintype ι] :
    IsOpen {x : SymmetricMatrix ι | x.toMatrix.PosDef} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have h : ∀ᶠ y in 𝓝 x, ∀ v ∈ Metric.sphere (0 : ι → ℝ) 1,
      0 < star v ⬝ᵥ y.toMatrix *ᵥ v := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro v hv
    have hc : Continuous (fun z : SymmetricMatrix ι × (ι → ℝ) =>
        star z.2 ⬝ᵥ z.1.toMatrix *ᵥ z.2) :=
      continuous_snd.star.dotProduct
        ((SymmetricMatrix.continuous_toMatrix.comp continuous_fst).matrix_mulVec continuous_snd)
    exact hc.continuousAt.eventually (lt_mem_nhds
      (Matrix.PosDef.dotProduct_mulVec_pos hx (ne_zero_of_mem_sphere one_ne_zero ⟨v, hv⟩)))
  filter_upwards [h] with y hy
  refine Matrix.PosDef.of_dotProduct_mulVec_pos y.isHermitian fun v hv => ?_
  have hv' : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  have hp := hy _ hv'
  rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul] at hp
  exact pos_of_mul_pos_right (pos_of_mul_pos_right hp (by positivity)) (by positivity)

/-- The interior of the positive semidefinite cone consists of positive definite matrices. -/
theorem mem_interior_positiveSemidefiniteCone_iff :
    x ∈ interior (positiveSemidefiniteCone ι : Set (SymmetricMatrix ι)) ↔
      x.toMatrix.PosDef := by
  constructor
  · classical
    intro hx
    have ht : Tendsto (fun t : ℝ => x - t • (1 : SymmetricMatrix ι)) (𝓝[>] 0) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ => x - t • (1 : SymmetricMatrix ι)) := by fun_prop
      simpa using hc.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
    obtain ⟨t, ht, h⟩ := (eventually_mem_nhdsWithin.and
      (ht.eventually (mem_interior_iff_mem_nhds.mp hx))).exists
    have hp := Matrix.PosDef.posSemidef_add ((mem_positiveSemidefiniteCone _).mp h)
      (Matrix.PosDef.one.smul (show 0 < t from ht))
    simpa using hp
  · intro hx
    exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
      ((isOpen_posDef ι).mem_nhds hx) fun _ hy => Matrix.PosDef.posSemidef hy)

variable [DecidableEq ι]

/-- The negative log determinant on the positive definite cone, extended by `⊤`. -/
noncomputable def sdpLogBarrier (x : SymmetricMatrix ι) : EReal := by
  classical
  exact if x.toMatrix.PosDef then ↑(-Real.log x.toMatrix.det) else ⊤

theorem sdpLogBarrier_of_posDef (hx : x.toMatrix.PosDef) :
    sdpLogBarrier x = ↑(-Real.log x.toMatrix.det) := by
  simp [sdpLogBarrier, hx]

theorem sdpLogBarrier_ne_top_iff :
    sdpLogBarrier x ≠ ⊤ ↔ x.toMatrix.PosDef := by
  simp [sdpLogBarrier]

open Polynomial in
private theorem hasDerivAt_det_one_add_smul (M : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (1 + t • M).det) M.trace 0 := by
  have h := Polynomial.hasDerivAt (1 + (X : Polynomial ℝ) • M.map C).det 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  simpa [eval_det, ← Matrix.smul_eq_mul_diagonal] using h

/-- Factor `X + t D` as `X (I + t X⁻¹ D)` to differentiate the negative log determinant. -/
theorem hasDerivAt_neg_log_det (hx : x.toMatrix.PosDef) (d : SymmetricMatrix ι) :
    HasDerivAt (fun t : ℝ => -Real.log (x + t • d).toMatrix.det)
      (-(x.toMatrix⁻¹ * d.toMatrix).trace) 0 := by
  have hdet := hx.det_pos.ne'
  have hd : HasDerivAt (fun t : ℝ => (x + t • d).toMatrix.det)
      (x.toMatrix.det * (x.toMatrix⁻¹ * d.toMatrix).trace) 0 := by
    convert (hasDerivAt_det_one_add_smul (x.toMatrix⁻¹ * d.toMatrix)).const_mul
      x.toMatrix.det using 1
    funext t
    rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mul]
    rfl
  simpa only [zero_smul, add_zero, mul_div_cancel_left₀ _ hdet] using!
    (hd.log (by simpa using hdet)).neg

/-- The barrier agrees locally with `-log det` in every symmetric direction. -/
theorem hasDerivAt_sdpLogBarrier (hx : x.toMatrix.PosDef) (d : SymmetricMatrix ι) :
    HasDerivAt (fun t : ℝ => (sdpLogBarrier (x + t • d)).toReal)
      (-(x.toMatrix⁻¹ * d.toMatrix).trace) 0 := by
  apply (hasDerivAt_neg_log_det hx d).congr_of_eventuallyEq
  have ht : Tendsto (fun t : ℝ => x + t • d) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => x + t • d) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [ht.eventually ((isOpen_posDef ι).mem_nhds hx)] with t ht
  rw [sdpLogBarrier_of_posDef ht, EReal.toReal_coe]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {A : SymmetricMatrix ι →L[ℝ] Y} {b y : Y} {c : SymmetricMatrix ι} {μ : ℝ}

/-- Stationarity of the barrier Lagrangian in all symmetric directions is exactly
the central slack equation. -/
theorem sdp_central_iff_stationary (hx : x.toMatrix.PosDef) :
    (c - A.adjoint y).toMatrix = μ • x.toMatrix⁻¹ ↔
      ∀ d : SymmetricMatrix ι, ⟪c - A.adjoint y, d⟫ +
        μ * deriv (fun t : ℝ => (sdpLogBarrier (x + t • d)).toReal) 0 = 0 := by
  simp only [(hasDerivAt_sdpLogBarrier hx _).deriv, mul_neg, add_neg_eq_zero]
  constructor
  · intro hs d
    rw [SymmetricMatrix.inner_eq_trace, hs, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  · intro h
    have hs : c - A.adjoint y = μ • SymmetricMatrix.ofMatrix _ x.isHermitian.inv := by
      apply ext_inner_right ℝ
      intro d
      rw [real_inner_smul_left]
      exact h d
    rw [hs]
    rfl

/-- The central slack `S = μ X⁻¹` is positive definite. Taking the trace of `X S = μ I`
gives a primal-dual gap of `n μ`. -/
theorem sdp_central_gap (hx : x.toMatrix.PosDef) (hAx : A x = b) (hμ : 0 < μ)
    (hs : (c - A.adjoint y).toMatrix = μ • x.toMatrix⁻¹) :
    (c - A.adjoint y).toMatrix.PosDef ∧
    y ∈ conicDualFeasible (positiveSemidefiniteCone ι) A c ∧
    (c.toMatrix * x.toMatrix).trace - ⟪b, y⟫ = Fintype.card ι * μ := by
  have hpd : (c - A.adjoint y).toMatrix.PosDef := hs.symm ▸ hx.inv.smul hμ
  refine ⟨hpd, mem_sdpDualFeasible_iff.mpr hpd.posSemidef, ?_⟩
  rw [sdp_gap_eq_trace (mem_sdpFeasible_iff.mpr ⟨hAx, hx.posSemidef⟩), hs, Matrix.mul_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hx.det_pos.ne'), Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, mul_comm]

end Optimlib
