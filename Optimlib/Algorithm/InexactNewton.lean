/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Newton
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Optimlib.Analysis.Convergence

/-!
# Local convergence of inexact Newton steps

The permitted linear residual is relative to the current equation residual.
Comparing with the exact Newton step separates the forcing error from the
quadratic remainder. The local ball and forcing cap follow from regularity at
the root. All rate estimates allow an iterate to equal the root.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Inexact Newton from `x` to `y`, with step `y - x` and forcing term `η`. -/
structure IsInexactNewtonStep (f : E → F) (x y : E) (η : ℝ) : Prop where
  differentiable : DifferentiableAt ℝ f x
  nonneg : 0 ≤ η
  residual_le : ‖f x + fderiv ℝ f x (y - x)‖ ≤ η * ‖f x‖

variable {f : E → F} {x y p : E} {L : ℝ≥0} {M K δ : ℝ}

/-- Zero forcing recovers the exact Newton equation and its unique solution. -/
theorem isInexactNewtonStep_zero_iff (hd : DifferentiableAt ℝ f x)
    (hi : (fderiv ℝ f x).IsInvertible) :
    IsInexactNewtonStep f x y 0 ↔ newtonStep f x = y := by
  rw [newtonStep_eq_iff hi, ← add_eq_zero_iff_eq_neg', ← norm_le_zero_iff]
  constructor
  · intro h
    simpa only [zero_mul] using h.residual_le
  · intro h
    exact ⟨hd, le_rfl, by rw [zero_mul]; exact h⟩

/-- The inverse Jacobian transports the linear residual to the difference
between the inexact and exact next points. -/
theorem IsInexactNewtonStep.dist_newtonStep_le (h : IsInexactNewtonStep f x y δ)
    (hi : (fderiv ℝ f x).IsInvertible) :
    dist y (newtonStep f x) ≤ ‖(fderiv ℝ f x).inverse‖ * (δ * ‖f x‖) := by
  have he : y - newtonStep f x = (fderiv ℝ f x).inverse (f x + fderiv ℝ f x (y - x)) := by
    rw [map_add, hi.inverse_apply_self, newtonStep]
    abel
  rw [dist_eq_norm, he]
  exact ((fderiv ℝ f x).inverse.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left h.residual_le (norm_nonneg _))

private theorem residual_le_of_root (hp : f p = 0)
    (hd : ∀ z ∈ segment ℝ x p, DifferentiableAt ℝ f z)
    (hK : ∀ z ∈ segment ℝ x p, ‖fderiv ℝ f z‖ ≤ K) : ‖f x‖ ≤ K * dist x p := by
  have h := (convex_segment x p).norm_image_sub_le_of_norm_fderiv_le hd hK
    (right_mem_segment ℝ x p) (left_mem_segment ℝ x p)
  rwa [hp, sub_zero, ← dist_eq_norm] at h

/-- One-step error bound. Only the segment to the root needs a Jacobian bound
and Lipschitz estimate, and only the current Jacobian needs an inverse. -/
theorem inexactNewton_error (h : IsInexactNewtonStep f x y δ) (hp : f p = 0)
    (hi : (fderiv ℝ f x).IsInvertible) (hM : ‖(fderiv ℝ f x).inverse‖ ≤ M)
    (hd : ∀ z ∈ segment ℝ x p, DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (fderiv ℝ f) (segment ℝ x p))
    (hK : ∀ z ∈ segment ℝ x p, ‖fderiv ℝ f z‖ ≤ K) :
    dist y p ≤ M * ((L : ℝ) * dist x p + K * δ) * dist x p := by
  have hb := residual_le_of_root hp hd hK
  calc
    dist y p ≤ dist y (newtonStep f x) + dist (newtonStep f x) p := dist_triangle _ _ _
    _ ≤ M * (δ * (K * dist x p)) + M * (L : ℝ) * dist x p ^ 2 := by
      apply add_le_add
      · exact (h.dist_newtonStep_le hi).trans (mul_le_mul hM
          (mul_le_mul_of_nonneg_left hb h.nonneg) (mul_nonneg h.nonneg (norm_nonneg _))
          ((norm_nonneg _).trans hM))
      · exact (dist_newtonStep_le hp hi hd hL).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hM L.coe_nonneg) (sq_nonneg _))
    _ = _ := by ring

/-- Local data for inexact Newton. The smallness condition involves both the
radius `r` and the largest permitted forcing term `ηmax`. -/
structure InexactNewtonBall (f : E → F) (p : E) (L : ℝ≥0) (r M K ηmax : ℝ) : Prop where
  radius_pos : 0 < r
  inverseBound_pos : 0 < M
  bound_pos : 0 < K
  forcing_pos : 0 < ηmax
  small : M * ((L : ℝ) * r + K * ηmax) < 1
  root : f p = 0
  differentiable : ∀ x ∈ closedBall p r, DifferentiableAt ℝ f x
  lipschitz : LipschitzOnWith L (fderiv ℝ f) (closedBall p r)
  isInvertible : ∀ ⦃x⦄, x ∈ closedBall p r → (fderiv ℝ f x).IsInvertible
  norm_inverse_le : ∀ ⦃x⦄, x ∈ closedBall p r → ‖(fderiv ℝ f x).inverse‖ ≤ M
  norm_le : ∀ ⦃x⦄, x ∈ closedBall p r → ‖fderiv ℝ f x‖ ≤ K

/-- Invertibility at the root and a locally Lipschitz derivative suffice for
uniform Jacobian and inverse bounds and a positive forcing cap. -/
theorem exists_inexactNewtonBall [CompleteSpace E] {s : Set E} (hs : s ∈ 𝓝 p)
    (hp : f p = 0) (hi : (fderiv ℝ f p).IsInvertible)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ f x) (hL : LipschitzOnWith L (fderiv ℝ f) s) :
    ∃ r M K ηmax, InexactNewtonBall f p L r M K ηmax := by
  let M := ‖(fderiv ℝ f p).inverse‖ + 1
  let K := ‖fderiv ℝ f p‖ + 1
  have hc := hL.continuousOn.continuousAt hs
  have hinv : ∀ᶠ x in 𝓝 p, (fderiv ℝ f x).IsInvertible := hc.eventually hi.eventually_nhds
  have hM : ∀ᶠ x in 𝓝 p, ‖(fderiv ℝ f x).inverse‖ < M :=
    ((hi.contDiffAt_map_inverse (n := 0)).continuousAt.comp hc).norm.eventually_lt
      continuousAt_const (lt_add_one _)
  have hK : ∀ᶠ x in 𝓝 p, ‖fderiv ℝ f x‖ < K :=
    hc.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨d, hdpos, h⟩ := nhds_basis_closedBall.mem_iff.mp
    ((eventually_mem_set.mpr hs).and (hinv.and (hM.and hK)))
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, M * ((L : ℝ) * t + K * t) < 1 := by
    have ht : ContinuousAt (fun t : ℝ => M * ((L : ℝ) * t + K * t)) 0 := by fun_prop
    exact ht.eventually_lt continuousAt_const (by simp)
  obtain ⟨b, hb, hb'⟩ := nhds_basis_closedBall.mem_iff.mp hsmall
  let r := min d b
  have hr : 0 < r := lt_min hdpos hb
  have hrb : r ∈ closedBall (0 : ℝ) b := by
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hr.le]
    exact min_le_right _ _
  have hsub : closedBall p r ⊆ closedBall p d := closedBall_subset_closedBall (min_le_left _ _)
  have hs' : closedBall p r ⊆ s := fun _ hx => (h (hsub hx)).1
  exact ⟨r, M, K, r, hr, by unfold M; positivity, by unfold K; positivity, hr, hb' hrb, hp,
    fun x hx => hd x (hs' hx), hL.mono hs', fun _ hx => (h (hsub hx)).2.1,
    fun _ hx => (h (hsub hx)).2.2.1.le, fun _ hx => (h (hsub hx)).2.2.2.le⟩

namespace InexactNewtonBall

variable {r ηmax : ℝ} (h : InexactNewtonBall f p L r M K ηmax)
include h

/-- The local error bound uses the actual forcing term, not its cap. -/
theorem error (hx : x ∈ closedBall p r) (hstep : IsInexactNewtonStep f x y δ) :
    dist y p ≤ M * ((L : ℝ) * dist x p + K * δ) * dist x p := by
  have hs := (convex_closedBall p r).segment_subset hx (mem_closedBall_self h.radius_pos.le)
  exact inexactNewton_error hstep h.root (h.isInvertible hx) (h.norm_inverse_le hx)
    (fun z hz => h.differentiable z (hs hz)) (h.lipschitz.mono hs) (fun _ hz => h.norm_le (hs hz))

/-- Uniform linear contraction of the distance to the root. -/
theorem dist_le (hx : x ∈ closedBall p r) (hstep : IsInexactNewtonStep f x y δ)
    (hδ : δ ≤ ηmax) : dist y p ≤ M * ((L : ℝ) * r + K * ηmax) * dist x p := by
  refine (h.error hx hstep).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) h.inverseBound_pos.le) dist_nonneg)
  · exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hx) L.coe_nonneg
  · exact mul_le_mul_of_nonneg_left hδ h.bound_pos.le

/-- The residual is at most the Jacobian bound times the error. -/
theorem residual_le (hx : x ∈ closedBall p r) : ‖f x‖ ≤ K * dist x p := by
  have hs := (convex_closedBall p r).segment_subset hx (mem_closedBall_self h.radius_pos.le)
  exact residual_le_of_root h.root (fun z hz => h.differentiable z (hs hz))
    (fun _ hz => h.norm_le (hs hz))

section Orbit

variable {u : ℕ → E} {η : ℕ → ℝ} (hu : u 0 ∈ closedBall p r)
  (hstep : ∀ k, IsInexactNewtonStep f (u k) (u (k + 1)) (η k)) (hη : ∀ k, η k ≤ ηmax)
include hu hstep hη

/-- Every orbit with forcing below the cap stays in the closed ball. -/
theorem mem (k : ℕ) : u k ∈ closedBall p r := by
  induction k with
  | zero => exact hu
  | succ k ih =>
    exact mem_closedBall.mpr ((h.dist_le ih (hstep k) (hη k)).trans
      ((mul_le_of_le_one_left dist_nonneg h.small.le).trans (mem_closedBall.mp ih)))

/-- Bounded forcing below the cap suffices for convergence to the root. -/
theorem tendsto : Tendsto u atTop (𝓝 p) := by
  have hq := mul_nonneg h.inverseBound_pos.le (add_nonneg (mul_nonneg L.coe_nonneg h.radius_pos.le)
    (mul_nonneg h.bound_pos.le h.forcing_pos.le))
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_zero_of_le_geometric (C := dist (u 0) p) hq h.small (fun _ => dist_nonneg)
    fun n => le_geom (u := fun k => dist (u k) p) hq n fun k _ => ?_
  exact h.dist_le (h.mem hu hstep hη k) (hstep k) (hη k)

/-- Vanishing forcing gives a superlinear estimate without dividing by a
possibly zero error. -/
theorem superlinear (hzero : Tendsto η atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ k in atTop, dist (u (k + 1)) p ≤ ε * dist (u k) p := by
  intro ε hε
  have he := tendsto_iff_dist_tendsto_zero.mp (h.tendsto hu hstep hη)
  have hl : Tendsto (fun k => M * ((L : ℝ) * dist (u k) p + K * η k)) atTop (𝓝 0) := by
    simpa using ((he.const_mul (L : ℝ)).add (hzero.const_mul K)).const_mul M
  filter_upwards [hl.eventually_lt_const hε] with k hk
  exact (h.error (h.mem hu hstep hη k) (hstep k)).trans
    (mul_le_mul_of_nonneg_right hk.le dist_nonneg)

/-- Forcing proportional to the residual gives a uniform quadratic bound. -/
theorem quadratic {C : ℝ} (hC : 0 ≤ C) (hηC : ∀ k, η k ≤ C * ‖f (u k)‖) (k : ℕ) :
    dist (u (k + 1)) p ≤ M * ((L : ℝ) + C * K ^ 2) * dist (u k) p ^ 2 := by
  have hk := h.mem hu hstep hη k
  have hb := (hηC k).trans (mul_le_mul_of_nonneg_left (h.residual_le hk) hC)
  refine (h.error hk (hstep k)).trans ?_
  calc
    _ ≤ M * ((L : ℝ) * dist (u k) p + K * (C * (K * dist (u k) p))) * dist (u k) p :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hb h.bound_pos.le) _) h.inverseBound_pos.le)
        dist_nonneg
    _ = _ := by ring

end Orbit

/-- With a residual-based stopping rule alone one can shrink the initial
ball so the forcing cap holds automatically. This also covers exact solves
(`C = 0`) and does not require a positive Lipschitz constant. -/
theorem exists_quadratic_radius {C : ℝ} (hC : 0 ≤ C) :
    ∃ ρ > 0, ∀ (u : ℕ → E) (η : ℕ → ℝ), u 0 ∈ closedBall p ρ →
      (∀ k, IsInexactNewtonStep f (u k) (u (k + 1)) (η k)) →
      (∀ k, η k ≤ C * ‖f (u k)‖) →
      (∀ k, u k ∈ closedBall p ρ) ∧ Tendsto u atTop (𝓝 p) ∧
        ∀ k, dist (u (k + 1)) p ≤ M * ((L : ℝ) + C * K ^ 2) * dist (u k) p ^ 2 := by
  let ρ := min r (ηmax / (C * K + 1))
  have hCK := mul_nonneg hC h.bound_pos.le
  have hd : 0 < C * K + 1 := add_pos_of_nonneg_of_pos hCK one_pos
  have hρ : 0 < ρ := lt_min h.radius_pos (div_pos h.forcing_pos hd)
  have hsmall : (C * K + 1) * ρ ≤ ηmax := (le_div_iff₀' hd).mp (min_le_right _ _)
  have hsub : closedBall p ρ ⊆ closedBall p r := closedBall_subset_closedBall (min_le_left _ _)
  refine ⟨ρ, hρ, ?_⟩
  intro u η hu hstep hηC
  have hcap (k : ℕ) (hk : u k ∈ closedBall p ρ) : η k ≤ ηmax := by
    have hb := (hηC k).trans (mul_le_mul_of_nonneg_left (h.residual_le (hsub hk)) hC)
    linarith only [hb, mul_le_mul_of_nonneg_left (mem_closedBall.mp hk) hCK, hsmall, hρ]
  have horbit (k : ℕ) : u k ∈ closedBall p ρ := by
    induction k with
    | zero => exact hu
    | succ k ih =>
      exact mem_closedBall.mpr ((h.dist_le (hsub ih) (hstep k) (hcap k ih)).trans
        ((mul_le_of_le_one_left dist_nonneg h.small.le).trans (mem_closedBall.mp ih)))
  have hη (k : ℕ) := hcap k (horbit k)
  exact ⟨horbit, h.tendsto (hsub hu) hstep hη, h.quadratic (hsub hu) hstep hη hC hηC⟩

end InexactNewtonBall

end Optimlib
