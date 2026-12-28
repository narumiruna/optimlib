/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor

/-!
# Second-order Taylor models along lines

The convention is `t² / 2` times the second directional derivative. For the objective
`xᵀAx / 2`, this derivative in direction `d` is `dᵀAd`, but the full Hessian is
`(A + Aᵀ) / 2`, even when the input matrix is not symmetric.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology Asymptotics
open scoped ContDiff

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The second directional derivative `D²f(x)[d,d]`, bundled as a quadratic map in `d`.
As with `fderiv`, a derivative interpretation requires differentiability. -/
noncomputable def directionalSecond (f : E → F) (x : E) : QuadraticMap ℝ E F :=
  LinearMap.BilinMap.toQuadraticMap (fderiv ℝ (fderiv ℝ f) x).toLinearMap₁₂

theorem directionalSecond_apply (f : E → F) (x d : E) :
    directionalSecond f x d = fderiv ℝ (fderiv ℝ f) x d d := rfl

/-- The second derivative of the restriction to a line is the quadratic map of the
second Fréchet derivative evaluated on the direction of the line. -/
theorem iteratedDeriv_two_line {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (d : E) :
    iteratedDeriv 2 (fun t : ℝ => f (x + t • d)) 0 = directionalSecond f x d := by
  let l (t : ℝ) := x + t • d
  have hl (t : ℝ) : HasDerivAt l d t := by
    simpa [l] using (((hasDerivAt_id' t).smul_const d).const_add x)
  have h0 : l 0 = x := by simp [l]
  have he : deriv (f ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ f (l t) d := by
    have hc : Tendsto l (𝓝 0) (𝓝 x) := h0 ▸ (hl 0).continuousAt
    filter_upwards [hc.eventually (hf.eventually (by simp))] with t ht
    exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hl t)).deriv
  have hd := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).hasFDerivAt.comp_hasDerivAt_of_eq 0 (hl 0) h0.symm
  change iteratedDeriv 2 (f ∘ l) 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  simpa [Function.comp_def, directionalSecond_apply] using
    (hd.clm_apply (hasDerivAt_const 0 d)).deriv

/-- Second-order Taylor expansion along a fixed direction, with a two-sided remainder.
Only local `C²` regularity at the base point is needed. -/
theorem isLittleO_taylor_two_line {f : E → F} {x : E} (hf : ContDiffAt ℝ 2 f x) (d : E) :
    (fun t : ℝ => f (x + t • d) - (f x + t • fderiv ℝ f x d +
      (t ^ 2 / 2) • directionalSecond f x d)) =o[𝓝 0] fun t => t ^ 2 := by
  let g (t : ℝ) := f (x + t • d)
  have hg : ContDiffAt ℝ 2 g 0 := by
    refine ContDiffAt.fun_comp (f := fun t : ℝ => x + t • d) 0 ?_ ?_
    · simpa using hf
    · exact contDiffAt_const.add (contDiffAt_id.fun_smul contDiffAt_const)
  have hg' : deriv g 0 = fderiv ℝ f x d := by
    have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
    exact ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 hl (by simp)).deriv
  -- Apply the one-variable theorem on a ball where the restriction is C².
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (hg.eventually (by simp))
  have h0 := Metric.mem_ball_self (x := (0 : ℝ)) hr
  have hc : ContDiffOn ℝ 2 g (Metric.ball 0 r) :=
    fun _ hy => (hs hy).contDiffWithinAt
  have h := taylor_isLittleO (n := 2) (convex_ball 0 r) h0 hc
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at h
  have h2 : iteratedDerivWithin 2 g (Metric.ball 0 r) 0 = directionalSecond f x d :=
    (iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn hg h0).trans
      (iteratedDeriv_two_line hf d)
  refine h.congr (fun t => ?_) (fun t => by simp)
  rw [taylorWithinEval_succ g 1, taylorWithinEval_succ g 0, taylor_within_zero_eval,
    iteratedDerivWithin_one, derivWithin_of_mem_nhds (Metric.ball_mem_nhds _ hr), hg', h2]
  norm_num [g, div_eq_mul_inv, mul_comm]

section Quadratic

variable [FiniteDimensional ℝ E]

/-- A quadratic map on a finite-dimensional real space is smooth. -/
theorem contDiff_quadraticMap (Q : QuadraticMap ℝ E F) {n : ℕ∞ω} :
    ContDiff ℝ n Q := by
  rw [← QuadraticMap.toQuadraticMap_associated ℝ Q]
  exact Q.associated.toContinuousBilinearMap.contDiff.clm_apply contDiff_id

/-- The derivative of a quadratic map at `x` is its polar map with first argument `x`. -/
theorem fderiv_quadraticMap (Q : QuadraticMap ℝ E F) :
    fderiv ℝ Q = ⇑Q.polarBilin.toContinuousBilinearMap := by
  funext x
  conv => lhs; rw [← QuadraticMap.toQuadraticMap_associated ℝ Q]
  refine (Q.associated.toContinuousBilinearMap.hasFDerivAt.clm_apply
    (hasFDerivAt_id x)).fderiv.trans ?_
  ext y
  change Q.associated x y + Q.associated y x = Q.polarBilin x y
  rw [← QuadraticMap.two_nsmul_associated ℝ Q, two_smul]
  exact congrArg (Q.associated x y + ·) (QuadraticMap.associated_isSymm ℝ Q y x)

/-- The second derivative of a quadratic map is its constant polar map. -/
theorem fderiv_fderiv_quadraticMap (Q : QuadraticMap ℝ E F) (x u v : E) :
    fderiv ℝ (fderiv ℝ Q) x u v = QuadraticMap.polar Q u v := by
  rw [fderiv_quadraticMap, ContinuousLinearMap.fderiv]
  rfl

/-- The second derivative of `Q` along `d` is twice `Q d`. -/
theorem directionalSecond_quadraticMap (Q : QuadraticMap ℝ E F) (x d : E) :
    directionalSecond Q x d = (2 : ℝ) • Q d := by
  rw [directionalSecond_apply, fderiv_fderiv_quadraticMap, Q.polar_self, two_smul, two_smul]

/-- For a quadratic map the second-order Taylor model is exact at every step. -/
theorem quadraticMap_taylor_two_line (Q : QuadraticMap ℝ E F) (x d : E) (t : ℝ) :
    Q (x + t • d) = Q x + t • fderiv ℝ Q x d + (t ^ 2 / 2) • directionalSecond Q x d := by
  rw [QuadraticMap.map_add Q, Q.map_smul, Q.polar_smul_right, fderiv_quadraticMap,
    LinearMap.toContinuousBilinearMap_apply, QuadraticMap.polarBilin_apply_apply,
    directionalSecond_quadraticMap, smul_smul, div_mul_cancel₀ _ two_ne_zero, sq, add_right_comm]

end Quadratic

section Matrix

open Matrix

variable {ι : Type*} [Fintype ι]

/-- Express the matrix objective as a bundled quadratic form. -/
theorem half_dotProduct_mulVec_eq [DecidableEq ι] (A : Matrix ι ι ℝ) :
    (fun y => (y ⬝ᵥ A *ᵥ y) / 2) = ⇑((1 / 2 : ℝ) • A.toQuadraticForm') := by
  funext y
  rw [smul_apply, toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    toLinearMap₂'_apply', smul_eq_mul]
  ring

/-- Only the symmetric part of `A` contributes to the Hessian of `yᵀAy / 2`. -/
theorem fderiv_fderiv_half_dotProduct_mulVec (A : Matrix ι ι ℝ) (x u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2)) x u v =
      u ⬝ᵥ ((1 / 2 : ℝ) • (A + Aᵀ)) *ᵥ v := by
  classical
  rw [half_dotProduct_mulVec_eq, fderiv_fderiv_quadraticMap]
  change QuadraticMap.polar ((1 / 2 : ℝ) • ⇑A.toQuadraticForm') u v = _
  rw [QuadraticMap.polar_smul, toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap,
    toLinearMap₂'_apply', toLinearMap₂'_apply', smul_mulVec, dotProduct_smul,
    add_mulVec, dotProduct_add, mulVec_transpose, dotProduct_mulVec v, dotProduct_comm _ u]

/-- A symmetric matrix represents the full second derivative. -/
theorem fderiv_fderiv_half_dotProduct_mulVec_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (x u v : ι → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2)) x u v = u ⬝ᵥ A *ᵥ v := by
  rw [fderiv_fderiv_half_dotProduct_mulVec, hA.eq, ← two_smul ℝ A, smul_smul]
  norm_num

/-- On the diagonal the formula holds for every matrix, symmetric or not. -/
theorem directionalSecond_half_dotProduct_mulVec (A : Matrix ι ι ℝ) (x d : ι → ℝ) :
    directionalSecond (fun y => (y ⬝ᵥ A *ᵥ y) / 2) x d = d ⬝ᵥ A *ᵥ d := by
  classical
  rw [half_dotProduct_mulVec_eq, directionalSecond_quadraticMap, smul_apply,
    toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, toLinearMap₂'_apply', smul_smul]
  norm_num

/-- A two-dimensional counterexample to using the original matrix off the diagonal. -/
theorem exists_fderiv_fderiv_half_dotProduct_mulVec_ne :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ), ¬ A.IsSymm ∧
      fderiv ℝ (fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2)) 0 u v ≠ u ⬝ᵥ A *ᵥ v := by
  refine ⟨Matrix.single 0 1 2, Pi.single 0 1, Pi.single 1 1, ?_, ?_⟩
  · intro h
    have he := congrFun (congrFun h.eq 0) 1
    norm_num [Matrix.single, Function.swap] at he
  · rw [fderiv_fderiv_half_dotProduct_mulVec]
    norm_num [single_dotProduct, mulVec_single, Matrix.single, Function.swap]

end Matrix

end Optimlib
