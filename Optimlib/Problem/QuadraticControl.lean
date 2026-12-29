/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Optimlib.Analysis.Descent
public import Optimlib.Problem.NearestPoint
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Optimlib.Analysis.QuadraticObjective

/-!
# Quadratic tracking and Tikhonov regularization

The bounded linear map `A` takes a control to its state. We assume this map is given;
we do not prove well-posedness of any underlying state equation. Eliminating the state
leaves a regularized least-squares problem. For positive control cost, Lax–Milgram
solves the normal equation without any finite-dimensionality assumption.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {U Y : Type*} [NormedAddCommGroup U] [NormedAddCommGroup Y]

/-- Tracking cost of a pair `(control, state)` with target `b` and control weight `r`. -/
noncomputable def quadraticTracking (b : Y) (r : ℝ) (p : U × Y) : ℝ :=
  halfSquaredDist b p.2 + r / 2 * ‖p.1‖ ^ 2

variable [InnerProductSpace ℝ U] [InnerProductSpace ℝ Y] (A : U →L[ℝ] Y) (b : Y) (r : ℝ)

/-- Reduced objective `‖A u - b‖² / 2 + r ‖u‖² / 2`. -/
noncomputable def tikhonov (u : U) : ℝ := quadraticTracking b r (u, A u)

/-- Eliminating the state preserves optimal controls in both directions. -/
theorem mem_minimizers_quadraticTracking_iff (u : U) (y : Y) :
    (u, y) ∈ minimizers (quadraticTracking b r) {p : U × Y | p.2 = A p.1} ↔
      y = A u ∧ u ∈ minimizers (tikhonov A b r) univ := by
  constructor
  · rintro ⟨(rfl : y = A u), h⟩
    exact ⟨rfl, mem_univ _, fun v _ => isMinOn_iff.mp h (v, A v) rfl⟩
  · rintro ⟨rfl, _, h⟩
    refine ⟨rfl, ?_⟩
    rintro ⟨v, z⟩ (rfl : z = A v)
    exact h (mem_univ v)

/-- The original solution set is the graph of the state map over the reduced solutions. -/
theorem minimizers_quadraticTracking :
    minimizers (quadraticTracking b r) {p : U × Y | p.2 = A p.1} =
      (fun u => (u, A u)) '' minimizers (tikhonov A b r) univ := by
  ext ⟨u, y⟩
  rw [mem_minimizers_quadraticTracking_iff]
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨u, h, rfl⟩
  · rintro ⟨v, h, e⟩
    cases e
    exact ⟨rfl, h⟩

/-- The tracking term is convex, so the control weight is a strong convexity modulus. -/
theorem strongConvexOn_tikhonov : StrongConvexOn univ r (tikhonov A b r) := by
  rw [strongConvexOn_iff_convex]
  have hc := ((convexOn_dist b convex_univ).pow (fun _ _ => dist_nonneg) 2).comp_linearMap
    A.toLinearMap
  simpa [tikhonov, quadraticTracking, halfSquaredDist, Function.comp_def, dist_eq_norm,
    div_eq_inv_mul] using hc.smul (show (0 : ℝ) ≤ 2⁻¹ by norm_num)

variable [CompleteSpace U] [CompleteSpace Y]

private noncomputable def tikhonovNormal : U →L[ℝ] U :=
  A.adjoint ∘L A + r • ContinuousLinearMap.id ℝ U

private theorem tikhonovNormal_inner (u v : U) :
    ⟪tikhonovNormal A r u, v⟫ = ⟪A u, A v⟫ + r * ⟪u, v⟫ := by
  simp [tikhonovNormal, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]

/-- The gradient is the residual of the adjoint normal equation. -/
theorem hasGradientAt_tikhonov (u : U) :
    HasGradientAt (tikhonov A b r) (A.adjoint (A u) + r • u - A.adjoint b) u := by
  have hs (v w : U) : ⟪tikhonovNormal A r v, w⟫ = ⟪v, tikhonovNormal A r w⟫ := by
    rw [real_inner_comm _ v, tikhonovNormal_inner, tikhonovNormal_inner,
      real_inner_comm (A w), real_inner_comm w]
  have heq : tikhonov A b r = fun v =>
      quadraticObjective (tikhonovNormal A r) (A.adjoint b) v + ‖b‖ ^ 2 / 2 := by
    funext v
    simp only [tikhonov, quadraticTracking, halfSquaredDist, norm_sub_sq_real, quadraticObjective,
      tikhonovNormal_inner, real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_left,
      real_inner_comm b (A v)]
    ring
  rw [heq, hasGradientAt_iff_hasFDerivAt]
  exact (hasGradientAt_quadraticObjective hs (A.adjoint b) u).hasFDerivAt.add_const _

variable {r}

/-- A global Lipschitz constant for the gradient, also valid on the trivial space. -/
theorem lipschitzWith_gradient_tikhonov (hr : 0 ≤ r) :
    LipschitzWith ⟨‖A‖ ^ 2 + r, by positivity⟩ (gradient (tikhonov A b r)) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  rw [dist_eq_norm, dist_eq_norm, (hasGradientAt_tikhonov A b r u).gradient,
    (hasGradientAt_tikhonov A b r v).gradient, sub_sub_sub_cancel_right]
  change ‖tikhonovNormal A r u - tikhonovNormal A r v‖ ≤ (‖A‖ ^ 2 + r) * ‖u - v‖
  rw [← map_sub, add_mul]
  change ‖(A.adjoint ∘L A) (u - v) + r • (u - v)‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [ContinuousLinearMap.norm_adjoint_comp_self, sq] using
      (A.adjoint ∘L A).le_opNorm (u - v)
  · rw [norm_smul, Real.norm_of_nonneg hr]

/-- For nonnegative weight the adjoint normal equation is necessary and sufficient. -/
theorem mem_minimizers_tikhonov_iff (hr : 0 ≤ r) (u : U) :
    u ∈ minimizers (tikhonov A b r) univ ↔ A.adjoint (A u) + r • u = A.adjoint b := by
  have hg := hasGradientAt_tikhonov A b r u
  rw [← sub_eq_zero, ← hg.gradient]
  constructor
  · intro h
    rw [gradient, (h.2.isLocalMin Filter.univ_mem).fderiv_eq_zero, map_zero]
  · intro h
    refine ⟨mem_univ _, fun v _ => ?_⟩
    have hl := add_inner_gradient_add_sq_le_of_strongConvexOn (strongConvexOn_tikhonov A b r)
      (mem_univ u) (mem_univ v) hg.differentiableAt
    rw [h, inner_zero_left, add_zero] at hl
    exact (le_add_of_nonneg_right (by positivity)).trans hl

/-- The coercive normal equation has a unique solution in a real Hilbert space. -/
theorem existsUnique_tikhonov (hr : 0 < r) : ∃! u, u ∈ minimizers (tikhonov A b r) univ := by
  let B := (innerSL ℝ).comp (tikhonovNormal A r)
  have hc : IsCoercive B := by
    refine ⟨r, hr, fun u => ?_⟩
    change r * ‖u‖ * ‖u‖ ≤ ⟪tikhonovNormal A r u, u⟫
    rw [mul_assoc, ← sq, tikhonovNormal_inner, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  refine (existsUnique_congr fun u => ?_).mpr
    (hc.continuousLinearEquivOfBilin.bijective.existsUnique (A.adjoint b))
  rw [mem_minimizers_tikhonov_iff A b hr.le,
    ← hc.unique_continuousLinearEquivOfBilin (v := u) (f := tikhonovNormal A r u) fun _ => rfl]
  rfl

/-- The positive weight also determines a unique optimal control-state pair. -/
theorem existsUnique_quadraticTracking (hr : 0 < r) :
    ∃! p, p ∈ minimizers (quadraticTracking b r) {p : U × Y | p.2 = A p.1} := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_tikhonov A b hr
  rw [minimizers_quadraticTracking]
  refine ⟨(u, A u), ⟨u, hu, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [huniq v hv]

/-- For the identity map regularization shrinks the target by `1 / (1 + r)`. -/
theorem minimizers_tikhonov_id (hr : 0 ≤ r) :
    minimizers (tikhonov (ContinuousLinearMap.id ℝ Y) b r) univ = {(1 + r)⁻¹ • b} := by
  ext u
  simp only [mem_minimizers_tikhonov_iff _ _ hr, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.id_apply, mem_singleton_iff,
    eq_inv_smul_iff₀ (show 1 + r ≠ 0 by positivity), add_smul, one_smul]

/-- With no penalty and a zero state map every control is optimal. -/
theorem minimizers_tikhonov_zero :
    minimizers (tikhonov (0 : U →L[ℝ] Y) b 0) univ = univ := by
  ext u
  simp [mem_minimizers_tikhonov_iff _ _ le_rfl]

/-- Uniqueness can fail at zero weight even when the state equation has a unique state. -/
theorem not_existsUnique_tikhonov_zero [Nontrivial U] :
    ¬ ∃! u, u ∈ minimizers (tikhonov (0 : U →L[ℝ] Y) b 0) univ := by
  rw [minimizers_tikhonov_zero]
  obtain ⟨u, v, huv⟩ := exists_pair_ne U
  exact fun h => huv (h.unique (mem_univ u) (mem_univ v))

end Optimlib
