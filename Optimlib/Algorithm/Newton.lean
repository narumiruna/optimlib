/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticObjective
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Optimlib.Analysis.Convergence

/-!
# Local quadratic convergence of Newton's method

At a nonsingular root, a locally Lipschitz derivative gives a closed ball on which
every Newton step solves the linearized equation and at least halves the error.
The sharper quadratic bound follows from the mean value inequality on the segment
to the root. Applying the result to a gradient locates a stationary point; without
more assumptions it need not be a minimizer. A symmetric uniformly positive
quadratic is minimized in one full step, even in infinite dimensions.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

section Equation

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Full Newton step for `f x = 0`. The inverse is totalized; the Newton equation
requires an invertible derivative, as in `newtonStep_eq_iff`. -/
noncomputable def newtonStep (f : E → F) (x : E) : E :=
  x - (fderiv ℝ f x).inverse (f x)

variable {f : E → F} {p x y : E} {L : ℝ≥0}

/-- The next point is the unique zero of the affine model at `x`. -/
theorem newtonStep_eq_iff (hi : (fderiv ℝ f x).IsInvertible) :
    newtonStep f x = y ↔ fderiv ℝ f x (y - x) = -f x := by
  rw [newtonStep, ← hi.injective.eq_iff, map_sub, map_sub, hi.self_apply_inverse]
  rw [sub_eq_iff_eq_add (a := fderiv ℝ f x y), neg_add_eq_sub, eq_comm]

/-- The local error bound uses only the segment from the current point to the root. -/
theorem dist_newtonStep_le (hp : f p = 0) (hi : (fderiv ℝ f x).IsInvertible)
    (hd : ∀ z ∈ segment ℝ x p, DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (fderiv ℝ f) (segment ℝ x p)) :
    dist (newtonStep f x) p ≤ ‖(fderiv ℝ f x).inverse‖ * (L : ℝ) * dist x p ^ 2 := by
  have hb (z : E) (hz : z ∈ segment ℝ x p) :
      ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ (L : ℝ) * ‖p - x‖ :=
    (hL.norm_sub_le hz (left_mem_segment ℝ x p)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) L.coe_nonneg)
  have h := (convex_segment x p).norm_image_sub_le_of_norm_fderiv_le' hd hb
    (left_mem_segment ℝ x p) (right_mem_segment ℝ x p)
  have he : newtonStep f x - p =
      (fderiv ℝ f x).inverse (f p - f x - fderiv ℝ f x (p - x)) := by
    rw [hp, zero_sub, map_sub, map_neg, hi.inverse_apply_self, newtonStep]
    abel
  rw [dist_eq_norm, he, dist_comm, dist_eq_norm]
  refine ((fderiv ℝ f x).inverse.le_opNorm _).trans ?_
  rw [sq, mul_assoc, ← mul_assoc (L : ℝ)]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- Local guarantees for full Newton steps in a closed ball around `p`.
`C` is the coefficient of the quadratic error bound. -/
structure NewtonBall (f : E → F) (p : E) (r C : ℝ) : Prop where
  radius_pos : 0 < r
  root : f p = 0
  isInvertible : ∀ ⦃x⦄, x ∈ closedBall p r → (fderiv ℝ f x).IsInvertible
  dist_le_sq : ∀ ⦃x⦄, x ∈ closedBall p r → dist (newtonStep f x) p ≤ C * dist x p ^ 2
  dist_le_half : ∀ ⦃x⦄, x ∈ closedBall p r → dist (newtonStep f x) p ≤ 1 / 2 * dist x p

/-- A nonsingular Jacobian at the root suffices: invertibility persists locally,
and continuity of inversion bounds the inverse norms. No division by `L` is needed. -/
theorem exists_newtonBall [CompleteSpace E] {s : Set E} (hs : s ∈ 𝓝 p)
    (hp : f p = 0) (hi : (fderiv ℝ f p).IsInvertible)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hL : LipschitzOnWith L (fderiv ℝ f) s) :
    ∃ r, NewtonBall f p r ((‖(fderiv ℝ f p).inverse‖ + 1) * (L : ℝ)) := by
  let M := ‖(fderiv ℝ f p).inverse‖ + 1
  have hc := hL.continuousOn.continuousAt hs
  have hinv : ∀ᶠ x in 𝓝 p, (fderiv ℝ f x).IsInvertible := hc.eventually hi.eventually_nhds
  have hnorm : ∀ᶠ x in 𝓝 p, ‖(fderiv ℝ f x).inverse‖ < M :=
    ((hi.contDiffAt_map_inverse (n := 0)).continuousAt.comp hc).norm.eventually_lt
      continuousAt_const (lt_add_one _)
  have hsmall : ∀ᶠ x in 𝓝 p, M * (L : ℝ) * dist x p < 1 / 2 := by
    have h : ContinuousAt (fun x => M * (L : ℝ) * dist x p) p := by fun_prop
    exact h.eventually_lt continuousAt_const (by norm_num)
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr hs).and (hinv.and (hnorm.and hsmall)))
  have hq (x : E) (hx : x ∈ closedBall p r) :
      dist (newtonStep f x) p ≤ M * (L : ℝ) * dist x p ^ 2 := by
    have hseg : segment ℝ x p ⊆ s := fun _ hz =>
      (h ((convex_closedBall p r).segment_subset hx (mem_closedBall_self hr.le) hz)).1
    refine (dist_newtonStep_le hp (h hx).2.1 (fun z hz => hd z (hseg hz)) (hL.mono hseg)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h hx).2.2.1.le L.coe_nonneg) (sq_nonneg _)
  refine ⟨r, hr, hp, fun _ hx => (h hx).2.1, hq, fun x hx => (hq x hx).trans ?_⟩
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h hx).2.2.2.le dist_nonneg

namespace NewtonBall

variable {r C : ℝ} (h : NewtonBall f p r C)
include h

/-- The closed ball is invariant, including starts on its boundary. -/
theorem mapsTo : MapsTo (newtonStep f) (closedBall p r) (closedBall p r) := by
  intro x hx
  apply mem_closedBall.mpr
  exact (h.dist_le_half hx).trans ((mul_le_of_le_one_left dist_nonneg
    (by norm_num : (1 : ℝ) / 2 ≤ 1)).trans (mem_closedBall.mp hx))

/-- The derivative is invertible at every iterate, including the initial point. -/
theorem isInvertible_iterate (hx : x ∈ closedBall p r) (k : ℕ) :
    (fderiv ℝ f ((newtonStep f)^[k] x)).IsInvertible :=
  h.isInvertible (h.mapsTo.iterate k hx)

/-- Uniform quadratic error recursion for the whole orbit. -/
theorem dist_iterate_succ_le (hx : x ∈ closedBall p r) (k : ℕ) :
    dist ((newtonStep f)^[k + 1] x) p ≤ C * dist ((newtonStep f)^[k] x) p ^ 2 := by
  rw [Function.iterate_succ_apply']
  exact h.dist_le_sq (h.mapsTo.iterate k hx)

/-- The geometric comparison alone suffices for convergence to the root. -/
theorem tendsto (hx : x ∈ closedBall p r) :
    Tendsto (fun k => (newtonStep f)^[k] x) atTop (𝓝 p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_zero_of_le_geometric (q := 1 / 2) (C := dist x p) (by norm_num)
    (by norm_num) (fun _ => dist_nonneg) fun k => ?_
  refine le_geom (u := fun i => dist ((newtonStep f)^[i] x) p) (by norm_num) k fun i _ => ?_
  rw [Function.iterate_succ_apply']
  exact h.dist_le_half (h.mapsTo.iterate i hx)

end NewtonBall

end Equation

section Gradient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Newton's method for the gradient equation near a stationary point with
invertible Hessian. Positive definiteness is not needed for local convergence. -/
theorem exists_newtonBall_gradient {f : H → ℝ} {p : H} {s : Set H} {L : ℝ≥0}
    (hs : s ∈ 𝓝 p) (hp : HasGradientAt f 0 p)
    (hi : (fderiv ℝ (gradient f) p).IsInvertible)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ (gradient f) x)
    (hL : LipschitzOnWith L (fderiv ℝ (gradient f)) s) :
    ∃ r, NewtonBall (gradient f) p r ((‖(fderiv ℝ (gradient f) p).inverse‖ + 1) * (L : ℝ)) :=
  exists_newtonBall hs hp.gradient hi hd hL

/-! ## Quadratic objectives -/

variable {A : H →L[ℝ] H}

/-- A full Newton step solves the gradient equation of any nonsingular symmetric
quadratic, even an indefinite one. -/
theorem newtonStep_gradient_quadraticObjective (hs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hi : A.IsInvertible) (b x : H) :
    newtonStep (gradient (quadraticObjective A b)) x = A.inverse b := by
  have hg : gradient (quadraticObjective A b) = fun y => A y - b :=
    funext fun y => (hasGradientAt_quadraticObjective hs b y).gradient
  have hd : fderiv ℝ (gradient (quadraticObjective A b)) x = A := by
    rw [hg]
    exact (A.hasFDerivAt.sub_const b).fderiv
  rw [newtonStep, hd, hg, map_sub, hi.inverse_apply_self, sub_sub_cancel]

/-- If the Hessian is positive semidefinite and invertible, the stationary point
reached in one full step is a global minimizer. -/
theorem isMinOn_newtonStep_quadraticObjective (hs : ∀ u v, ⟪A u, v⟫ = ⟪u, A v⟫)
    (hi : A.IsInvertible) (hpos : ∀ u, 0 ≤ ⟪A u, u⟫) (b x : H) :
    IsMinOn (quadraticObjective A b) univ (newtonStep (gradient (quadraticObjective A b)) x) := by
  rw [newtonStep_gradient_quadraticObjective hs hi, isMinOn_univ_iff]
  intro y
  have h := hpos (y - A.inverse b)
  rw [map_sub, hi.self_apply_inverse, inner_sub_left, inner_sub_right, inner_sub_right,
    hs y (A.inverse b), hi.self_apply_inverse, real_inner_comm b y] at h
  unfold quadraticObjective
  rw [hi.self_apply_inverse]
  linarith only [h]

/-- Uniform positivity gives a bounded inverse on a real Hilbert space by
Lax–Milgram. Symmetry is only needed to identify the quadratic's Hessian. -/
theorem isInvertible_of_uniform_inner_pos {m : ℝ} (hm : 0 < m)
    (hpos : ∀ u, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫) : A.IsInvertible := by
  let B : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp A
  have hc : IsCoercive B := by
    refine ⟨m, hm, fun u => ?_⟩
    rw [mul_assoc, ← sq]
    exact hpos u
  refine ⟨hc.continuousLinearEquivOfBilin, ContinuousLinearMap.ext fun u => ?_⟩
  exact (hc.unique_continuousLinearEquivOfBilin (f := A u) (v := u) fun _ => rfl).symm

/-- In finite dimensions strict positivity alone gives invertibility of the Hessian. -/
theorem isInvertible_of_inner_pos [FiniteDimensional ℝ H]
    (hpos : ∀ u : H, u ≠ 0 → 0 < ⟪A u, u⟫) : A.IsInvertible := by
  have hinj : Function.Injective A.toLinearMap := by
    intro x y hxy
    by_contra h
    have hx := hpos (x - y) (sub_ne_zero.mpr h)
    change A x = A y at hxy
    rw [map_sub, hxy, sub_self, inner_zero_left] at hx
    exact lt_irrefl _ hx
  exact ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hinj)), rfl⟩

end Gradient

end Optimlib
