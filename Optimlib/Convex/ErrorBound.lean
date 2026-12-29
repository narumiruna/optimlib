module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Optimlib.Problem.Basic
import Optimlib.Analysis.Descent
import Optimlib.Convex.Minimizers
import Optimlib.Problem.NearestPoint

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H]

def HasSolutionQuadraticGrowth (f : H → ℝ) (m α : ℝ) : Prop :=
  (minimizers f univ).Nonempty ∧
    ∀ x, α * infDist x (minimizers f univ) ^ 2 / 2 ≤ f x - m

variable [InnerProductSpace ℝ H] [CompleteSpace H]

def HasRestrictedSecant (f : H → ℝ) (β : ℝ) : Prop :=
  (minimizers f univ).Nonempty ∧
    ∀ x, ∀ p ∈ minimizers f univ, dist x p = infDist x (minimizers f univ) →
      β * dist x p ^ 2 ≤ ⟪gradient f x, x - p⟫

def HasGradientErrorBound (f : H → ℝ) (κ : ℝ) : Prop :=
  (minimizers f univ).Nonempty ∧ ∀ x, infDist x (minimizers f univ) ≤ κ * ‖gradient f x‖

def HasPL (f : H → ℝ) (m μ : ℝ) : Prop :=
  ∀ x, 2 * μ * (f x - m) ≤ ‖gradient f x‖ ^ 2

variable {f : H → ℝ} {z : H} {α β κ : ℝ}

private theorem exists_nearest_minimizer (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : IsMinOn f univ z) (x : H) :
    ∃ p ∈ minimizers f univ, dist x p = infDist x (minimizers f univ) := by
  have hne : (minimizers f univ).Nonempty := ⟨z, mem_univ _, hz⟩
  have hcl : IsClosed (minimizers f univ) := by
    have he : minimizers f univ = {p | f p ≤ f z} := by
      ext p
      exact ⟨fun hp => hp.2 (mem_univ z), fun hp => ⟨mem_univ _, fun _ hy => hp.trans (hz hy)⟩⟩
    rw [he]
    exact isClosed_le hd.continuous continuous_const
  obtain ⟨p, ⟨hp, h⟩, _⟩ := existsUnique_nearestPoint hne hcl (convex_minimizers hc) x
  refine ⟨p, hp, le_antisymm ((le_infDist hne).mpr fun y hy => ?_) (infDist_le_dist_of_mem hp)⟩
  have hle := isMinOn_iff.mp h y hy
  rwa [dist_comm, dist_comm x, dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
    (norm_nonneg _), ← div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2)]

private theorem gap_le_inner (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hz : IsMinOn f univ z) {x p : H} (hp : p ∈ minimizers f univ) :
    f x - f z ≤ ⟪gradient f x, x - p⟫ := by
  have h := add_inner_gradient_le_of_convexOn hc (mem_univ x) (mem_univ p) (hd x)
  rw [← neg_sub x p, inner_neg_right, eq_of_mem_minimizers hp ⟨mem_univ _, hz⟩] at h
  linarith only [h]

theorem HasSolutionQuadraticGrowth.restrictedSecant (hg : HasSolutionQuadraticGrowth f (f z) α)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hz : IsMinOn f univ z) :
    HasRestrictedSecant f (α / 2) := by
  refine ⟨hg.1, fun x p hp he => ?_⟩
  rw [he, div_mul_eq_mul_div]
  exact (hg.2 x).trans (gap_le_inner hc hd hz hp)

theorem HasRestrictedSecant.gradientErrorBound (hr : HasRestrictedSecant f β)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hβ : 0 < β) :
    HasGradientErrorBound f β⁻¹ := by
  refine ⟨hr.1, fun x => ?_⟩
  obtain ⟨z, _, hz⟩ := hr.1
  obtain ⟨p, hp, he⟩ := exists_nearest_minimizer hc hd hz x
  rw [← he, le_inv_mul_iff₀ hβ]
  rcases dist_nonneg (x := x) (y := p) |>.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  apply le_of_mul_le_mul_right _ h
  rw [mul_assoc, ← sq]
  exact (hr.2 x p hp he).trans (by rw [dist_eq_norm]; exact real_inner_le_norm _ _)

theorem HasGradientErrorBound.pl (hb : HasGradientErrorBound f κ)
    (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hz : IsMinOn f univ z) (hκ : 0 < κ) :
    HasPL f (f z) (1 / (2 * κ)) := by
  intro x
  obtain ⟨p, hp, he⟩ := exists_nearest_minimizer hc hd hz x
  have h := (gap_le_inner (x := x) hc hd hz hp).trans (real_inner_le_norm _ _)
  rw [← dist_eq_norm, he] at h
  have hle := h.trans (mul_le_mul_of_nonneg_left (hb.2 x) (norm_nonneg _))
  field_simp
  linarith only [hle]

end Optimlib
