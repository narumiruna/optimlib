/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticModel
public import Optimlib.Optimality.FirstOrder
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Critical directions and the Lagrangian Hessian

The critical cone does not depend on a choice of multipliers. At a KKT point the
linearized inequality must be an equality for every positive multiplier, but not
necessarily for every active constraint.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Linearized feasible directions in which the objective does not increase to first order. -/
def criticalCone (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Set X :=
  {d | d ∈ linearizedCone g h x ∧ ⟪gradient f x, d⟫ ≤ 0}

variable [Fintype ι] [Fintype κ]

/-- The Lagrangian for inequalities `g i ≤ 0` and equalities `h j = 0`. -/
noncomputable def lagrangian (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ)
    (μ : ι → ℝ) (ν : κ → ℝ) (x : X) : ℝ :=
  f x + ∑ i, μ i * g i x + ∑ j, ν j * h j x

/-- The quadratic form of the Lagrangian Hessian with the multipliers held fixed. -/
noncomputable def lagrangianHessian (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ)
    (x : X) (μ : ι → ℝ) (ν : κ → ℝ) : QuadraticMap ℝ X ℝ :=
  directionalSecond (lagrangian f g h μ ν) x

variable {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x d : X} {μ : ι → ℝ} {ν : κ → ℝ}

omit [FiniteDimensional ℝ X] in
theorem contDiffAt_lagrangian (hf : ContDiffAt ℝ 2 f x) (hg : ∀ i, ContDiffAt ℝ 2 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 2 (h j) x) (μ : ι → ℝ) (ν : κ → ℝ) :
    ContDiffAt ℝ 2 (lagrangian f g h μ ν) x := by
  unfold lagrangian
  exact (hf.add (ContDiffAt.sum fun i _ => contDiffAt_const.mul (hg i))).add
    (ContDiffAt.sum fun j _ => contDiffAt_const.mul (hh j))

/-- Complementarity makes the Lagrangian equal to the objective at the KKT point. -/
theorem KKT.lagrangian_eq (hk : KKT f g h x μ ν) : lagrangian f g h μ ν x = f x := by
  simp [lagrangian, hk.complementary, hk.feasible.2]

/-- The Lagrangian bounds the objective from below on the feasible set. -/
theorem KKT.lagrangian_le (hk : KKT f g h x μ ν) {y : X} (hy : y ∈ feasibleSet g h) :
    lagrangian f g h μ ν y ≤ f y := by
  simp only [lagrangian, hy.2, mul_zero, Finset.sum_const_zero, add_zero]
  exact add_le_of_nonpos_right (Finset.sum_nonpos fun i _ =>
    mul_nonpos_of_nonneg_of_nonpos (hk.nonneg i) (hy.1 i))

/-- Stationarity is the vanishing of the derivative of the Lagrangian. -/
theorem KKT.fderiv_lagrangian (hk : KKT f g h x μ ν) (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x) :
    fderiv ℝ (lagrangian f g h μ ν) x = 0 := by
  have hd : HasFDerivAt (lagrangian f g h μ ν)
      (fderiv ℝ f x + ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x) x :=
    (hf.hasFDerivAt.fun_add (HasFDerivAt.fun_sum fun i _ =>
      (hg i).hasFDerivAt.const_mul (μ i))).fun_add (HasFDerivAt.fun_sum fun j _ =>
        (hh j).hasFDerivAt.const_mul (ν j))
  rw [hd.fderiv]
  simpa only [map_add, map_sum, map_smul, toDual_gradient, map_zero] using
    congrArg (InnerProductSpace.toDual ℝ X) hk.stationarity

/-- A critical direction is tangent to every constraint with a positive multiplier. -/
theorem KKT.inner_gradient_eq_zero_of_pos (hk : KKT f g h x μ ν)
    (hd : d ∈ criticalCone f g h x) {i : ι} (hi : 0 < μ i) : ⟪gradient (g i) x, d⟫ = 0 := by
  have hn : ∀ k ∈ Finset.univ, μ k * ⟪gradient (g k) x, d⟫ ≤ 0 := by
    intro k _
    by_cases ha : k ∈ activeSet g x
    · exact mul_nonpos_of_nonneg_of_nonpos (hk.nonneg k) (hd.1.1 k ha)
    · rw [hk.eq_zero_of_not_active ha, zero_mul]
  have hs : ⟪gradient f x, d⟫ + ∑ k, μ k * ⟪gradient (g k) x, d⟫ = 0 := by
    simpa only [inner_add_left, sum_inner, real_inner_smul_left, hd.1.2, mul_zero,
      Finset.sum_const_zero, add_zero, inner_zero_left] using
      congrArg (fun z => ⟪z, d⟫) hk.stationarity
  have he := le_antisymm (Finset.sum_nonpos hn) (hs.ge.trans (add_le_of_nonpos_left hd.2))
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonpos hn).mp he i
    (Finset.mem_univ i))).resolve_left hi.ne'

end Optimlib.NLP
