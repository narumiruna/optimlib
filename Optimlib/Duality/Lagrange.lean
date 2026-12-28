/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Data.EReal.Operations
public import Mathlib.Order.SaddlePoint
public import Optimlib.Problem.Basic

/-!
# Lagrange duality for cone inequalities

We minimize `f` subject to `-g x ∈ K`. A multiplier belongs to the positive dual
of `K`. The dual function can be `⊥`, even when the primal minimum is finite.
Neither weak duality nor the saddle point tests require convexity.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Feasibility for the cone inequality `g x ≤ 0` in the order induced by `K`. -/
def lagrangeFeasible (K : ProperCone ℝ Y) (g : X → Y) : Set X := {x | -g x ∈ K}

/-- The Lagrangian uses a plus sign for a nonpositive constraint. -/
noncomputable def lagrangian (f : X → ℝ) (g : X → Y) (x : X) (y : Y) : ℝ :=
  f x + ⟪g x, y⟫

/-- The infimum over all primal points, without imposing the cone constraint. -/
noncomputable def lagrangeDualFunction (f : X → ℝ) (g : X → Y) (y : Y) : EReal :=
  optimalValue (fun x => lagrangian f g x y) Set.univ

/-- The gap at a candidate pair. Nonnegativity requires feasibility on both sides. -/
noncomputable def primalDualGap (f : X → ℝ) (g : X → Y) (x : X) (y : Y) : EReal :=
  f x - lagrangeDualFunction f g y

variable {K : ProperCone ℝ Y} {f : X → ℝ} {g : X → Y} {x : X} {y : Y}

theorem mem_lagrangeFeasible_iff : x ∈ lagrangeFeasible K g ↔ -g x ∈ K := Iff.rfl

theorem lagrangeDualFunction_le (f : X → ℝ) (g : X → Y) (x : X) (y : Y) :
    lagrangeDualFunction f g y ≤ lagrangian f g x y :=
  optimalValue_le _ (Set.mem_univ x)

theorem le_lagrangeDualFunction_iff {v : ℝ} :
    (v : EReal) ≤ lagrangeDualFunction f g y ↔ ∀ x, v ≤ lagrangian f g x y := by
  simp [lagrangeDualFunction, le_optimalValue_iff]

theorem primalDualGap_eq_zero_iff :
    primalDualGap f g x y = 0 ↔ lagrangeDualFunction f g y = f x := by
  rw [primalDualGap, le_antisymm_iff, EReal.sub_nonpos,
    EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _)), and_comm,
    ← le_antisymm_iff]

variable [CompleteSpace Y]

/-- The supremum over dual feasible multipliers. Equality with the primal value
alone does not assert that either extremum is attained. -/
noncomputable def lagrangeDualValue (K : ProperCone ℝ Y) (f : X → ℝ) (g : X → Y) : EReal :=
  ⨆ y ∈ ProperCone.innerDual (K : Set Y), lagrangeDualFunction f g y

theorem lagrangian_le_of_feasible (f : X → ℝ) (hx : x ∈ lagrangeFeasible K g)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) : lagrangian f g x y ≤ f x := by
  have h := ProperCone.mem_innerDual.mp hy (show -g x ∈ K from hx)
  simpa [lagrangian, inner_neg_left] using h

theorem lagrangeDualFunction_le_optimalValue (f : X → ℝ) (g : X → Y)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) :
    lagrangeDualFunction f g y ≤ optimalValue f (lagrangeFeasible K g) :=
  le_optimalValue_iff.mpr fun x hx => (lagrangeDualFunction_le f g x y).trans
    (EReal.coe_le_coe (lagrangian_le_of_feasible f hx hy))

theorem lagrangeDualFunction_le_dualValue (f : X → ℝ) (g : X → Y)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) :
    lagrangeDualFunction f g y ≤ lagrangeDualValue K f g := by
  apply le_iSup₂ y hy

/-- Weak duality, including infeasible and unbounded problems. -/
theorem lagrangeWeakDuality (K : ProperCone ℝ Y) (f : X → ℝ) (g : X → Y) :
    lagrangeDualValue K f g ≤ optimalValue f (lagrangeFeasible K g) :=
  iSup₂_le fun _ => lagrangeDualFunction_le_optimalValue f g

theorem primalDualGap_nonneg (f : X → ℝ) (hx : x ∈ lagrangeFeasible K g)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) : 0 ≤ primalDualGap f g x y :=
  (EReal.sub_nonneg (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))).mpr
    ((lagrangeDualFunction_le_optimalValue f g hy).trans (optimalValue_le f hx))

/-- A feasible pair has zero gap precisely when both sides attain equal values. -/
theorem primalDualGap_eq_zero_iff_optimal (hx : x ∈ lagrangeFeasible K g)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) :
    primalDualGap f g x y = 0 ↔ x ∈ minimizers f (lagrangeFeasible K g) ∧
      IsMaxOn (lagrangeDualFunction f g) (ProperCone.innerDual (K : Set Y) : Set Y) y ∧
      lagrangeDualValue K f g = optimalValue f (lagrangeFeasible K g) := by
  rw [primalDualGap_eq_zero_iff, mem_minimizers_iff_optimalValue]
  have hd := lagrangeDualFunction_le_dualValue f g hy
  have hw := lagrangeWeakDuality K f g
  have hp := optimalValue_le f hx
  constructor
  · intro h
    have he := hp.trans h.ge
    exact ⟨⟨hx, le_antisymm hp (h.ge.trans (hd.trans hw))⟩,
      fun z hz => (lagrangeDualFunction_le_optimalValue f g hz).trans he,
      le_antisymm hw (he.trans hd)⟩
  · rintro ⟨⟨_, hp'⟩, hm, hv⟩
    rw [← hp', ← hv]
    exact le_antisymm hd (iSup₂_le fun _ hz => hm hz)

/-- In a saddle pair, maximization over the dual cone forces primal feasibility.
Only membership of the multiplier must be supplied separately. -/
theorem lagrangian_isSaddlePointOn_iff (hy : y ∈ ProperCone.innerDual (K : Set Y)) :
    IsSaddlePointOn Set.univ (ProperCone.innerDual (K : Set Y) : Set Y) (lagrangian f g) x y ↔
      x ∈ lagrangeFeasible K g ∧ primalDualGap f g x y = 0 := by
  rw [primalDualGap_eq_zero_iff]
  constructor
  · intro h
    have hx : -g x ∈ K := by
      rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
      intro z hz
      have hh := h x (Set.mem_univ x) (z + y) ((ProperCone.innerDual _).add_mem hz hy)
      simpa [lagrangian, inner_add_right, inner_neg_right, real_inner_comm z] using hh
    refine ⟨hx, le_antisymm ((lagrangeDualFunction_le_optimalValue f g hy).trans
      (optimalValue_le f (show x ∈ lagrangeFeasible K g from hx))) ?_⟩
    apply le_lagrangeDualFunction_iff.mpr
    intro u
    simpa [lagrangian] using h u (Set.mem_univ u) 0 (ProperCone.innerDual _).zero_mem
  · rintro ⟨hx, he⟩ u _ z hz
    exact (lagrangian_le_of_feasible f hx hz).trans (le_lagrangeDualFunction_iff.mp he.ge u)

/-- With feasibility on both sides the zero-gap test reduces to complementarity
and unconstrained minimization of the Lagrangian. -/
theorem primalDualGap_eq_zero_iff_complementary (hx : x ∈ lagrangeFeasible K g)
    (hy : y ∈ ProperCone.innerDual (K : Set Y)) :
    primalDualGap f g x y = 0 ↔ ⟪g x, y⟫ = 0 ∧
      IsMinOn (fun u => lagrangian f g u y) Set.univ x := by
  rw [primalDualGap_eq_zero_iff]
  constructor
  · intro h
    have hl := le_lagrangeDualFunction_iff.mp h.ge
    have he := le_antisymm (lagrangian_le_of_feasible f hx hy) (hl x)
    exact ⟨by simpa [lagrangian] using he, fun u _ => he.le.trans (hl u)⟩
  · rintro ⟨hc, hm⟩
    have h := (mem_minimizers_iff_optimalValue.mp
      (show x ∈ minimizers (fun u => lagrangian f g u y) Set.univ from ⟨Set.mem_univ _, hm⟩)).2
    simpa [lagrangeDualFunction, lagrangian, hc] using h

/-- Relax the constraint to `g x ≤ b`. A multiplier attaining the primal value
supports the perturbed value from below with slope `-y`. -/
theorem lagrange_rhs_support (hy : y ∈ ProperCone.innerDual (K : Set Y))
    (hv : lagrangeDualFunction f g y = optimalValue f (lagrangeFeasible K g)) (b : Y) :
    optimalValue f (lagrangeFeasible K g) - (⟪b, y⟫ : EReal) ≤
      optimalValue f {x | b - g x ∈ K} := by
  rw [← hv, le_optimalValue_iff]
  intro x hx
  have h := ProperCone.mem_innerDual.mp hy (show b - g x ∈ K from hx)
  rw [inner_sub_left, sub_nonneg] at h
  apply EReal.sub_le_of_le_add
  rw [← EReal.coe_add]
  exact (lagrangeDualFunction_le f g x y).trans (EReal.coe_le_coe (add_le_add_right h _))

end Optimlib
