module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Optimlib.Convex.Bregman
import Optimlib.Convex.GradientCriteria

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {C U : Set H} {f h : H → ℝ} {μ L : ℝ}

private theorem convexOn_weighted_sub_iff (ho : IsOpen U) (hc : Convex ℝ U)
    (dh : DifferentiableOn ℝ h U) (df : DifferentiableOn ℝ f U) (a b : ℝ) :
    ConvexOn ℝ U (fun x => a * h x - b * f x) ↔ ∀ x ∈ U, ∀ y ∈ U,
      b * bregman f (gradient f) y x ≤ a * bregman h (gradient h) y x := by
  have d (x : H) (hx : x ∈ U) :=
    ((dh.differentiableAt (ho.mem_nhds hx)).hasFDerivAt.const_mul a).fun_sub
      ((df.differentiableAt (ho.mem_nhds hx)).hasFDerivAt.const_mul b)
  rw [convexOn_iff_gradient_support ho hc
    (fun x hx => (d x hx).differentiableAt.differentiableWithinAt)]
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y =>
    forall_congr' fun _ => ?_
  simp [bregman, inner_gradient_left, (d x hx).fderiv]
  constructor <;> intro hle <;> linarith only [hle]

theorem convexOn_sub_iff_relativeSmooth (ho : IsOpen U) (hc : ConvexOn ℝ U h)
    (dh : DifferentiableOn ℝ h U) (df : DifferentiableOn ℝ f U) (L : ℝ) :
    ConvexOn ℝ U (fun x => L * h x - f x) ↔ ∀ x ∈ U, ∀ y ∈ U,
      bregman f (gradient f) y x ≤ L * bregman h (gradient h) y x := by
  simpa only [one_mul] using convexOn_weighted_sub_iff ho hc.1 dh df L 1

theorem convexOn_sub_iff_relativeStrongConvex (ho : IsOpen U) (hc : ConvexOn ℝ U h)
    (dh : DifferentiableOn ℝ h U) (df : DifferentiableOn ℝ f U) (μ : ℝ) :
    ConvexOn ℝ U (fun x => f x - μ * h x) ↔ ∀ x ∈ U, ∀ y ∈ U,
      μ * bregman h (gradient h) y x ≤ bregman f (gradient f) y x := by
  simpa only [one_mul] using convexOn_weighted_sub_iff ho hc.1 df dh 1 μ

structure HasRelativeBoundsOn (C U : Set H) (f h : H → ℝ) (μ L : ℝ) : Prop where
  subset : U ⊆ C
  convex : ConvexOn ℝ C h
  diff_h : ∀ x ∈ U, DifferentiableAt ℝ h x
  diff_f : ∀ x ∈ U, DifferentiableAt ℝ f x
  nonneg : 0 ≤ μ
  le : μ ≤ L
  pos : 0 < L
  lower : ∀ x ∈ U, ∀ y ∈ C, μ * bregman h (gradient h) y x ≤ bregman f (gradient f) y x
  upper : ∀ x ∈ U, ∀ y ∈ C, bregman f (gradient f) y x ≤ L * bregman h (gradient h) y x

theorem HasRelativeBoundsOn.of_convexOn (ho : IsOpen U) (hc : ConvexOn ℝ U h)
    (dh : DifferentiableOn ℝ h U) (df : DifferentiableOn ℝ f U)
    (hμ : 0 ≤ μ) (hle : μ ≤ L) (hL : 0 < L)
    (hl : ConvexOn ℝ U (fun x => f x - μ * h x)) (hu : ConvexOn ℝ U (fun x => L * h x - f x)) :
    HasRelativeBoundsOn U U f h μ L :=
  ⟨Set.Subset.rfl, hc, fun _ hx => dh.differentiableAt (ho.mem_nhds hx),
    fun _ hx => df.differentiableAt (ho.mem_nhds hx), hμ, hle, hL,
    (convexOn_sub_iff_relativeStrongConvex ho hc dh df μ).mp hl,
    (convexOn_sub_iff_relativeSmooth ho hc dh df L).mp hu⟩

end Optimlib
