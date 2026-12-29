/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Duality.Conic
public import Optimlib.Duality.FacialReduction
public import Optimlib.Problem.Reformulation

/-!
# Conic duality after facial reduction

Changing variables to the span of the final face preserves the entire primal
slice, the extended value and all minimizers. A relative Slater point gives
attainment of the reduced dual at a finite value. Its slack need only pair
nonnegatively with the face, not with the original cone. Restricting the
codomain of the equations to their range is a separate, optional step.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {K F : ProperCone ℝ X} {A : X →L[ℝ] Y} {b y : Y} {c : X}

section Coordinates

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  {D : ProperCone ℝ U} {i : U →L[ℝ] X}

/-- An exact parametrization of a cone also parametrizes each affine slice. -/
theorem image_conicFeasible_of_image_eq (A : X →L[ℝ] Y) (b : Y)
    (hi : i '' (D : Set U) = (F : Set X)) :
    i '' conicFeasible D (A.comp i) b = conicFeasible F A b := by
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu.1, hi.subset ⟨u, hu.2, rfl⟩⟩
  · rintro ⟨he, hx⟩
    obtain ⟨u, hu, rfl⟩ := show x ∈ i '' (D : Set U) by rwa [hi]
    exact ⟨u, ⟨he, hu⟩, rfl⟩

/-- Pulling back the cost and equations tests the original slack on the exact
image of the cone. The parametrization need not be injective. -/
theorem mem_conicDualFeasible_iff_of_image_eq [CompleteSpace X] [CompleteSpace Y]
    [CompleteSpace U] (hi : i '' (D : Set U) = (F : Set X)) :
    y ∈ conicDualFeasible D (A.comp i) (i.adjoint c) ↔
      c - A.adjoint y ∈ ProperCone.innerDual (F : Set X) := by
  change i.adjoint c - (A.comp i).adjoint y ∈ ProperCone.innerDual (D : Set U) ↔ _
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply, ← map_sub, ← hi]
  simp only [ProperCone.mem_innerDual, ContinuousLinearMap.adjoint_inner_right, Set.forall_mem_image]

end Coordinates

section Reduction

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {ys : List Y}

/-- The inclusion of the span recovers every original feasible point after any
certified chain of cuts, even before the chain terminates. -/
theorem FacialChain.image_conicFeasible (h : FacialChain A b K ys F) :
    (coneSpan F).subtypeL '' conicFeasible (spanCone F) (A.comp (coneSpan F).subtypeL) b =
      conicFeasible K A b :=
  (image_conicFeasible_of_image_eq A b (image_spanCone F)).trans h.conicFeasible_eq

/-- The extended infimum is unchanged, including for an unbounded objective. -/
theorem FacialChain.optimalValue_eq (h : FacialChain A b K ys F) (c : X) :
    optimalValue (fun u => ⟪(coneSpan F).subtypeL.adjoint c, u⟫)
        (conicFeasible (spanCone F) (A.comp (coneSpan F).subtypeL) b) =
      optimalValue (fun x => ⟪c, x⟫) (conicFeasible K A b) :=
  optimalValue_eq_of_image_eq h.image_conicFeasible fun u _ =>
    (coneSpan F).subtypeL.adjoint_inner_left u c

/-- The image of the reduced minimizers is the whole original solution set. -/
theorem FacialChain.image_minimizers_eq (h : FacialChain A b K ys F) (c : X) :
    (coneSpan F).subtypeL '' minimizers (fun u => ⟪(coneSpan F).subtypeL.adjoint c, u⟫)
        (conicFeasible (spanCone F) (A.comp (coneSpan F).subtypeL) b) =
      minimizers (fun x => ⟪c, x⟫) (conicFeasible K A b) :=
  image_minimizers_eq_of_image_eq h.image_conicFeasible fun u _ =>
    (coneSpan F).subtypeL.adjoint_inner_left u c

/-- The reduced dual tests the ambient slack on `F`, not on `K`. -/
theorem mem_reduced_dual_iff :
    y ∈ conicDualFeasible (spanCone F) (A.comp (coneSpan F).subtypeL)
        ((coneSpan F).subtypeL.adjoint c) ↔
      c - A.adjoint y ∈ ProperCone.innerDual (F : Set X) :=
  mem_conicDualFeasible_iff_of_image_eq (image_spanCone F)

/-- Every original dual feasible multiplier is feasible for the reduced dual. -/
theorem FacialChain.conicDualFeasible_subset (h : FacialChain A b K ys F) (c : X) :
    conicDualFeasible K A c ⊆ conicDualFeasible (spanCone F) (A.comp (coneSpan F).subtypeL)
      ((coneSpan F).subtypeL.adjoint c) :=
  fun _ hy => mem_reduced_dual_iff.mpr (ProperCone.innerDual_le_innerDual h.isConeFace.2.subset hy)

/-- A relative Slater point at the endpoint gives a reduced dual maximizer
attaining the finite original primal value. No rank assumption is needed. -/
theorem reduced_dual_attainment (h : FacialChain A b K ys F) (hs : RelativeSlater F A b)
    {v : ℝ} (hv : optimalValue (fun x => ⟪c, x⟫) (conicFeasible K A b) = (v : EReal)) :
    ∃ y ∈ conicDualFeasible (spanCone F) (A.comp (coneSpan F).subtypeL)
        ((coneSpan F).subtypeL.adjoint c),
      ⟪b, y⟫ = v ∧ IsMaxOn (fun w => ⟪b, w⟫)
        (conicDualFeasible (spanCone F) (A.comp (coneSpan F).subtypeL)
          ((coneSpan F).subtypeL.adjoint c)) y := by
  obtain ⟨u, hu, he⟩ := hs
  exact conic_dual_attainment ⟨u, he, hu⟩ ((h.optimalValue_eq c).trans hv)

/-- A reduced maximizer certifies original dual optimality if its slack also
belongs to the positive dual of the original cone. -/
theorem FacialChain.dual_optimal_of_slack_mem (h : FacialChain A b K ys F)
    (hm : IsMaxOn (fun w => ⟪b, w⟫)
      (conicDualFeasible (spanCone F) (A.comp (coneSpan F).subtypeL)
        ((coneSpan F).subtypeL.adjoint c)) y)
    (hk : c - A.adjoint y ∈ ProperCone.innerDual (K : Set X)) :
    y ∈ conicDualFeasible K A c ∧ IsMaxOn (fun w => ⟪b, w⟫) (conicDualFeasible K A c) y :=
  ⟨hk, fun _ hw => hm (h.conicDualFeasible_subset c hw)⟩

end Reduction

section Range

variable {B : X →L[ℝ] Y} {x : X}

/-- Removing redundant equations by using the range as codomain gives a surjection. -/
theorem surjective_rangeRestrict (B : X →L[ℝ] Y) : Function.Surjective B.rangeRestrict :=
  B.toLinearMap.surjective_rangeRestrict

/-- A feasible point supplies the proof needed to restrict the right-hand side. -/
theorem mem_range_of_conicFeasible (hx : x ∈ conicFeasible K B b) : b ∈ B.range :=
  ⟨x, hx.1⟩

/-- The restricted and unrestricted equations have identical solutions. -/
theorem rangeRestrict_eq_iff (B : X →L[ℝ] Y) (hb : b ∈ B.range) (x : X) :
    B.rangeRestrict x = ⟨b, hb⟩ ↔ B x = b :=
  Subtype.ext_iff

/-- Deleting redundant equations preserves the entire conic slice. -/
theorem conicFeasible_rangeRestrict (K : ProperCone ℝ X) (B : X →L[ℝ] Y) (hb : b ∈ B.range) :
    conicFeasible K B.rangeRestrict ⟨b, hb⟩ = conicFeasible K B b := by
  ext x
  exact and_congr_left' (rangeRestrict_eq_iff B hb x)

/-- The dual objective is unchanged when the range inclusion lifts a multiplier. -/
theorem inner_rangeRestrict_rhs (B : X →L[ℝ] Y) (hb : b ∈ B.range) (z : B.range) :
    ⟪(⟨b, hb⟩ : B.range), z⟫ = ⟪b, B.range.subtypeL z⟫ := rfl

variable [FiniteDimensional ℝ X] [CompleteSpace Y]

/-- The adjoint action is unchanged by lifting a multiplier from the range. -/
theorem adjoint_rangeRestrict_apply (B : X →L[ℝ] Y) (z : B.range) :
    B.rangeRestrict.adjoint z = B.adjoint (B.range.subtypeL z) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- The restricted multiplier and its lift have exactly the same dual slack. -/
theorem mem_conicDualFeasible_rangeRestrict_iff (B : X →L[ℝ] Y) (z : B.range) :
    z ∈ conicDualFeasible K B.rangeRestrict c ↔ B.range.subtypeL z ∈ conicDualFeasible K B c := by
  simp only [conicDualFeasible, Set.mem_ofPred_eq, adjoint_rangeRestrict_apply]

end Range

end Optimlib
