import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

theorem affine_gradient_criteria (a b : ℝ) :
    let f := fun z : ℝ => a * z + b
    ConvexOn ℝ (Ioi 0) f ∧ ∀ x ∈ Ioi 0, ∀ y ∈ Ioi 0,
      f x + ⟪gradient f x, y - x⟫ = f y := by
  intro f
  have hd (x : ℝ) : HasDerivAt f a x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).const_mul a).add_const b)
  have hd' : DifferentiableOn ℝ f (Ioi 0) :=
    fun x _ => (hd x).differentiableAt.differentiableWithinAt
  have hg (x : ℝ) : gradient f x = a := (hd x).hasGradientAt'.gradient
  have hf := (convexOn_iff_gradient_monotone isOpen_Ioi (convex_Ioi _) hd').mpr
    (by simp [hg])
  refine ⟨hf, fun x hx y hy => le_antisymm
    ((convexOn_iff_gradient_support isOpen_Ioi (convex_Ioi _) hd').mp hf x hx y hy) ?_⟩
  rw [hg, Real.inner_apply]
  exact le_of_eq (by unfold f; ring)

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem rank_one_quadratic_singular :
    let A : Plane →L[ℝ] Plane := (EuclideanSpace.proj 0).smulRight !₂[1, 0]
    let f := quadraticObjective A 0
    ConvexOn ℝ univ f ∧ ¬ HessianPosOn univ (fun _ => A) ∧
      ∀ m > 0, ¬ StrongConvexOn univ m f := by
  intro A f
  have ha (u v : Plane) : ⟪A u, v⟫ = u 0 * v 0 := by
    simp [A, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  have hs (u v : Plane) : ⟪A u, v⟫ = ⟪u, A v⟫ := by
    rw [real_inner_comm (A v) u, ha, ha, mul_comm]
  have hg : gradient f = A := by
    funext x
    simpa using (hasGradientAt_quadraticObjective hs 0 x).gradient
  have hh : HasLocalHessian univ f (fun _ => A) := by
    refine ⟨isOpen_univ, convex_univ, ?_, ?_, fun _ _ => hs, ?_⟩
    · exact (contDiff_const.mul (A.contDiff.inner ℝ contDiff_id) |>.sub
        (contDiff_const.inner ℝ contDiff_id)).contDiffOn
    · rw [hg]
      exact fun _ _ => A.hasFDerivAt
    · intro _ _ u
      rw [ha]
      exact mul_self_nonneg _
  have hd := hh.smooth.of_le (m := 2) (by norm_num)
  let d : Plane := !₂[0, 1]
  have hd0 : d ≠ 0 := by
    intro he
    have := congrArg (fun v : Plane => v 1) he
    norm_num [d] at this
  have he : ⟪A d, d⟫ = 0 := by simp [ha, d]
  refine ⟨(convexOn_iff_hessian_nonneg isOpen_univ convex_univ hd).mpr ?_,
    fun hp => (hp 0 (mem_univ _) d hd0).ne he.symm, ?_⟩
  · intro x hx u
    rw [(hh.hasFDerivAt x hx).fderiv]
    exact hh.nonneg x hx u
  · intro m hm h
    have hbound := (strongConvexOn_iff_hessian_lower_bound isOpen_univ convex_univ hd).mp h
      0 (mem_univ _) d
    rw [(hh.hasFDerivAt 0 (mem_univ _)).fderiv, he] at hbound
    exact not_lt_of_ge hbound (mul_pos hm (pow_pos (norm_pos_iff.mpr hd0) 2))

theorem neg_square_negative_curvature :
    let f := fun z : ℝ => -(z ^ 2)
    ⟪fderiv ℝ (gradient f) 0 1, (1 : ℝ)⟫ < 0 ∧ ¬ ConvexOn ℝ univ f := by
  intro f
  have hd : ContDiffOn ℝ 2 f univ := ((contDiff_id.pow 2).neg).contDiffOn
  have hg : gradient f = fun x => -2 * x := by
    funext x
    rw [gradient_eq_deriv', (hasDerivAt_pow 2 x).fun_neg.deriv]
    norm_num
  have he : ⟪fderiv ℝ (gradient f) 0 1, (1 : ℝ)⟫ < 0 := by
    rw [hg, ((hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)).hasFDerivAt.fderiv]
    norm_num [Real.inner_apply]
  exact ⟨he, fun hf => he.not_ge
    ((convexOn_iff_hessian_nonneg isOpen_univ convex_univ hd).mp hf 0 (mem_univ _) 1)⟩

theorem fourth_power_strict_not_strong :
    let f := fun x : ℝ => x ^ 4
    StrictConvexOn ℝ univ f ∧ ∀ m > 0, ¬ StrongConvexOn univ m f := by
  intro f
  have he : deriv f = fun x => 4 * x ^ 3 := by
    funext x
    rw [(hasDerivAt_pow 4 x).deriv]
    norm_num
  constructor
  · apply StrictMono.strictConvexOn_univ_of_deriv (continuous_pow 4)
    rw [he]
    exact (Odd.strictMono_pow (by decide : Odd 3)).const_mul (by norm_num)
  intro m hm hf
  have hd : ContDiffOn ℝ 2 f univ := (contDiff_id.pow 4).contDiffOn
  have hg : gradient f = fun x => 4 * x ^ 3 := by
    funext x
    rw [gradient_eq_deriv', he]
  have h := (strongConvexOn_iff_hessian_lower_bound isOpen_univ convex_univ hd).mp hf
    0 (mem_univ _) 1
  rw [hg, ((hasDerivAt_pow 3 (0 : ℝ)).const_mul (4 : ℝ)).hasFDerivAt.fderiv] at h
  norm_num [Real.inner_apply] at h
  exact hm.not_ge h

theorem strongConvexOn_bregman_crosscheck {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {s : Set H} {f : H → ℝ} {m : ℝ}
    (hs : IsOpen s) (hc : Convex ℝ s) (hd : DifferentiableOn ℝ f s) (hm : 0 < m) :
    ConvexOn ℝ s (fun x => f x - m / 2 * ‖x‖ ^ 2) ↔ IsBregmanOn s s f (gradient f) m := by
  rw [← strongConvexOn_iff_convex, strongConvexOn_iff_gradient_support hs hc hd]
  constructor
  · intro h
    refine ⟨Subset.rfl, hm, fun x hx y hy => ?_⟩
    unfold bregman
    linarith only [h x hx y hy]
  intro h x hx y hy
  have hb := h.support x hx y hy
  unfold bregman at hb
  linarith only [hb]

theorem half_square_strong_monotonicity :
    let f := fun x : ℝ => x ^ 2 / 2
    StrongConvexOn univ 1 f ∧ ∀ x y, ‖x - y‖ ^ 2 = ⟪gradient f x - gradient f y, x - y⟫ := by
  intro f
  have hg (x : ℝ) : HasGradientAt f x x := by
    apply HasDerivAt.hasGradientAt'
    refine ((hasDerivAt_pow 2 x).div_const 2).congr_deriv ?_
    norm_num
  have hd : Differentiable ℝ f := fun x => (hg x).differentiableAt
  have he (x y : ℝ) : ‖x - y‖ ^ 2 = ⟪gradient f x - gradient f y, x - y⟫ := by
    rw [(hg x).gradient, (hg y).gradient, real_inner_self_eq_norm_sq]
  refine ⟨(strongConvexOn_iff_gradient_strongly_monotone isOpen_univ convex_univ
    hd.differentiableOn).mpr ?_, he⟩
  exact fun x _ y _ => by rw [one_mul, he]

end Optimlib.Examples

#print axioms Optimlib.convexOn_iff_gradient_support
#print axioms Optimlib.convexOn_iff_gradient_monotone
#print axioms Optimlib.strongConvexOn_iff_gradient_strongly_monotone
#print axioms Optimlib.strongConvexOn_iff_gradient_support
#print axioms Optimlib.strongConvexOn_iff_hessian_lower_bound
#print axioms Optimlib.convexOn_iff_hessian_nonneg
#print axioms Optimlib.Examples.affine_gradient_criteria
#print axioms Optimlib.Examples.rank_one_quadratic_singular
#print axioms Optimlib.Examples.neg_square_negative_curvature
#print axioms Optimlib.Examples.fourth_power_strict_not_strong
#print axioms Optimlib.Examples.strongConvexOn_bregman_crosscheck
#print axioms Optimlib.Examples.half_square_strong_monotonicity
