/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.NaturalResidual

/-!
# Bregman divergence and proximal steps

The center field `g` gives a quadratic lower support for `h` on the feasible
set `C`. Only centers in `U` need such supports. This allows boundary points
as test points and does not require `U` to be open in the ambient space.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {C U : Set H} {h : H → ℝ} {g : H → H} {σ : ℝ} {x v p u : H}

/-- Divergence of the test point `u` from the center `x`. -/
noncomputable def bregman (h : H → ℝ) (g : H → H) (u x : H) : ℝ :=
  h u - h x - ⟪g x, u - x⟫

/-- Strong supports with modulus `σ` at all admissible centers. -/
structure IsBregmanOn (C U : Set H) (h : H → ℝ) (g : H → H) (σ : ℝ) : Prop where
  subset : U ⊆ C
  pos : 0 < σ
  support : ∀ x ∈ U, ∀ u ∈ C, σ * ‖u - x‖ ^ 2 / 2 ≤ bregman h g u x

/-- A prox certificate for the linear term `v` at `x`, tested on all of `C`. -/
def IsBregmanStep (C U : Set H) (g : H → H) (x v p : H) : Prop :=
  p ∈ U ∧ ∀ u ∈ C, 0 ≤ ⟪v + g p - g x, u - p⟫

/-- A prox map must return another center. Its values outside `U` are immaterial. -/
def IsBregmanProx (C U : Set H) (g : H → H) (P : H → H → H) : Prop :=
  ∀ x ∈ U, ∀ v, IsBregmanStep C U g x v (P x v)

/-- Pointwise solvability at centers suffices to select a prox map. -/
theorem exists_bregmanProx (hs : ∀ x ∈ U, ∀ v, ∃ p, IsBregmanStep C U g x v p) :
    ∃ P, IsBregmanProx C U g P := by
  choose! P hP using hs
  exact ⟨P, hP⟩

/-- The divergence is nonnegative at every feasible test point. -/
theorem IsBregmanOn.nonneg (hb : IsBregmanOn C U h g σ) (hx : x ∈ U) (hu : u ∈ C) :
    0 ≤ bregman h g u x :=
  (div_nonneg (mul_nonneg hb.pos.le (sq_nonneg _)) (by norm_num)).trans (hb.support x hx u hu)

/-- Three-point identity, with both divergences based at `x` on the left. -/
theorem bregman_three_point (h : H → ℝ) (g : H → H) (u p x : H) :
    bregman h g u x - bregman h g p x - bregman h g u p = ⟪g p - g x, u - p⟫ := by
  simp only [bregman, inner_sub_left, inner_sub_right]
  ring

/-- The three-point bound for a certified update. -/
theorem IsBregmanStep.three_point (hp : IsBregmanStep C U g x v p) (h : H → ℝ) (hu : u ∈ C) :
    ⟪v, p - u⟫ ≤ bregman h g u x - bregman h g p x - bregman h g u p := by
  have hv := hp.2 u hu
  rw [add_sub_assoc, inner_add_left] at hv
  rw [bregman_three_point, ← neg_sub u p, inner_neg_right]
  exact neg_le_iff_add_nonneg'.mpr hv

/-- A certified step is the unique feasible minimizer, even among noncenters. -/
theorem IsBregmanStep.minimizers_eq (hp : IsBregmanStep C U g x v p)
    (hb : IsBregmanOn C U h g σ) :
    minimizers (fun u => ⟪v, u⟫ + bregman h g u x) C = {p} := by
  have hg (u : H) (hu : u ∈ C) :
      ⟪v, p⟫ + bregman h g p x + σ * ‖u - p‖ ^ 2 / 2 ≤ ⟪v, u⟫ + bregman h g u x := by
    have hv := hp.three_point h hu
    rw [inner_sub_right] at hv
    linarith only [hv, hb.support p hp.1 u hu]
  have hσ := hb.pos
  rw [Set.eq_singleton_iff_unique_mem]
  refine ⟨⟨hb.subset hp.1, isMinOn_iff.mpr fun u hu => ?_⟩, fun u hu => ?_⟩
  · exact (le_add_of_nonneg_right (by positivity)).trans (hg u hu)
  · by_contra hne
    have hn : 0 < ‖u - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hlt : 0 < σ * ‖u - p‖ ^ 2 / 2 := by positivity
    exact (not_le_of_gt (lt_of_lt_of_le (lt_add_of_pos_right _ hlt) (hg u hu.1)))
      (isMinOn_iff.mp hu.2 p (hb.subset hp.1))

/-- The squared norm potential yields half the squared distance. -/
theorem bregman_quadratic (u x : H) :
    bregman (fun z => ‖z‖ ^ 2 / 2) id u x = ‖u - x‖ ^ 2 / 2 := by
  rw [bregman, id_eq, inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real,
    real_inner_comm u x]
  ring

/-- For the quadratic potential all feasible points can serve as centers. -/
theorem isBregmanOn_quadratic (C : Set H) :
    IsBregmanOn C C (fun z => ‖z‖ ^ 2 / 2) id 1 := by
  refine ⟨Set.Subset.rfl, zero_lt_one, fun x _ u _ => ?_⟩
  rw [bregman_quadratic, one_mul]

variable [CompleteSpace H] (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)

/-- For the identity center field the certificate characterizes metric projection. -/
theorem isBregmanStep_iff_metricProjection (x v p : H) :
    IsBregmanStep C C id x v p ↔ metricProjection hne hcl hc (x - v) = p := by
  rw [IsBregmanStep, metricProjection_eq_iff, id_eq, id_eq,
    show v + p - x = p - (x - v) by abel]

/-- Metric projection after translation supplies a quadratic prox map. -/
theorem isBregmanProx_metricProjection :
    IsBregmanProx C C id (fun x v => metricProjection hne hcl hc (x - v)) :=
  fun x _ v => (isBregmanStep_iff_metricProjection hne hcl hc x v _).mpr rfl

end Optimlib
