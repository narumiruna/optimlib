/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Algorithm.QuadraticPenalty
import Optimlib.Analysis.Convergence
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Method of multipliers for affine equalities

The multiplier of `A x - b` enters with a plus sign. After each exact solve, the
same sign in the update gives stationarity with the new multiplier. For a convex
objective the residuals tend to zero, without uniqueness of the primal solves.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Augment the quadratic penalty for `A x = b` with the unscaled multiplier `y`. -/
noncomputable def augmentedLagrangian (f : E → ℝ) (A : E →L[ℝ] F) (b : F) (ρ : ℝ)
    (y : F) (x : E) : ℝ :=
  quadraticPenalty f (fun v => A v - b) ρ x + ⟪y, A x - b⟫

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {f : E → ℝ} {A : E →L[ℝ] F} {b y y' : F} {ρ : ℝ} {u : E} {p : E × F}

/-- Differentiating the squared residual adds `ρ • (A u - b)` to the multiplier. -/
theorem hasGradientAt_augmentedLagrangian (A : E →L[ℝ] F) (b : F) (ρ : ℝ) (y : F)
    (hd : DifferentiableAt ℝ f u) :
    HasGradientAt (augmentedLagrangian f A b ρ y)
      (gradient f u + A.adjoint (y + ρ • (A u - b))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hr := (A.hasFDerivAt (x := u)).sub_const b
  have hq := hd.hasGradientAt.hasFDerivAt.fun_add (hr.norm_sq.const_mul (ρ / 2))
  refine (hq.fun_add ((hasFDerivAt_const y u).inner ℝ hr)).congr_fderiv ?_
  ext v
  change ⟪gradient f u, v⟫ + ρ / 2 * (2 • ⟪A u - b, A v⟫) +
    (⟪y, A v⟫ + ⟪(0 : F), A u - b⟫) = ⟪gradient f u + A.adjoint (y + ρ • (A u - b)), v⟫
  rw [two_smul, inner_zero_left, inner_add_left, A.adjoint_inner_left, inner_add_left,
    real_inner_smul_left]
  ring

/-- An exact solve satisfies the ordinary stationarity equation at the updated multiplier. -/
theorem augmentedLagrangian_stationarity (hd : DifferentiableAt ℝ f u)
    (hu : IsMinOn (augmentedLagrangian f A b ρ y) univ u) :
    gradient f u + A.adjoint (y + ρ • (A u - b)) = 0 := by
  have hg := hasGradientAt_augmentedLagrangian A b ρ y hd
  exact (map_eq_zero_iff _ (InnerProductSpace.toDual ℝ E).injective).mp
    ((hu.isLocalMin univ_mem).hasFDerivAt_eq_zero hg.hasFDerivAt)

/-- The decrease in squared distance to a KKT multiplier pays for the squared update. -/
theorem multiplier_descent (hρ : 0 < ρ) (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hp : kktResidual A b f p = 0) (hu : IsMinOn (augmentedLagrangian f A b ρ y) univ u)
    (hy : y' = y + ρ • (A u - b)) :
    ‖y' - p.2‖ ^ 2 + ρ ^ 2 * ‖A u - b‖ ^ 2 ≤ ‖y - p.2‖ ^ 2 := by
  have hs : gradient f u + A.adjoint y' = 0 := hy.symm ▸ augmentedLagrangian_stationarity (hd u) hu
  have hs₀ : gradient f p.1 + A.adjoint p.2 = 0 := congrArg Prod.fst hp
  have hf : A p.1 = b := sub_eq_zero.mp (congrArg Prod.snd hp)
  have hm : 0 ≤ ⟪gradient f u - gradient f p.1, u - p.1⟫ := by
    have h := add_inner_gradient_le_of_convexOn hc (mem_univ u) (mem_univ p.1) (hd u)
    rw [← neg_sub u p.1, inner_neg_right] at h
    rw [inner_sub_left]
    linarith only [h, add_inner_gradient_le_of_convexOn hc (mem_univ p.1) (mem_univ u) (hd p.1)]
  rw [eq_neg_of_add_eq_zero_left hs, eq_neg_of_add_eq_zero_left hs₀, neg_sub_neg,
    ← map_sub, A.adjoint_inner_left, map_sub, hf, ← neg_sub y' p.2, inner_neg_left, neg_nonneg] at hm
  rw [show y - p.2 = y' - p.2 - ρ • (A u - b) by rw [hy]; abel,
    norm_sub_sq_real (y' - p.2), real_inner_smul_right, norm_smul,
    Real.norm_of_nonneg hρ.le, mul_pow]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hρ.le hm]

/-- Along any trajectory of exact solves at one fixed positive weight, the primal
residual tends to zero. The initial multiplier is arbitrary. -/
theorem multiplier_residual_tendsto (hρ : 0 < ρ) (hc : ConvexOn ℝ univ f)
    (hd : Differentiable ℝ f) (hp : kktResidual A b f p = 0) {u : ℕ → E} {y : ℕ → F}
    (hu : ∀ n, IsMinOn (augmentedLagrangian f A b ρ (y n)) univ (u n))
    (hy : ∀ n, y (n + 1) = y n + ρ • (A (u n) - b)) :
    Tendsto (fun n => A (u n) - b) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => ‖A (u n) - b‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_zero_of_telescope (v := fun n => ‖y n - p.2‖ ^ 2 / ρ ^ 2)
      (b := 0) (fun _ => by positivity) (fun _ => sq_nonneg _) fun n => ?_
    rw [← sub_div, le_div_iff₀' (sq_pos_of_pos hρ), le_sub_iff_add_le']
    exact multiplier_descent hρ hc hd hp (hu n) (hy n)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

end Optimlib
