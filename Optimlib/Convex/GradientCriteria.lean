module

public import Optimlib.Analysis.Descent
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Convex.Deriv

@[expose] public section

set_option autoImplicit false

open Set Filter Topology AffineMap
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {s : Set H} {f : H → ℝ} {m : ℝ}

theorem convexOn_iff_gradient_support (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, f x + ⟪gradient f x, y - x⟫ ≤ f y := by
  refine ⟨fun hf _ hx _ hy => add_inner_gradient_le_of_convexOn hf hx hy
    (hd.differentiableAt (hs.mem_nhds hx)), fun h => ⟨hc, ?_⟩⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ s := hc hx hy ha hb hab
  have hz' : a * ⟪gradient f z, x - z⟫ + b * ⟪gradient f z, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    simp [z]
  change f z ≤ a * f x + b * f y
  linarith only [hz', congrArg (· * f z) hab, mul_le_mul_of_nonneg_left (h z hz x hx) ha,
    mul_le_mul_of_nonneg_left (h z hz y hy) hb]

theorem convexOn_iff_gradient_monotone (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ y ∈ s, 0 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
  rw [convexOn_iff_gradient_support hs hc hd]
  constructor
  · intro h x hx y hy
    have hxy := h x hx y hy
    rw [← neg_sub x y, inner_neg_right] at hxy
    rw [inner_sub_left]
    linarith only [hxy, h y hy x hx]
  intro h x hx y hy
  let l : ℝ → H := lineMap x y
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ s :=
    hc.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ l) ⟪gradient f (l t), y - x⟫ t :=
    (hd.differentiableAt (hs.mem_nhds (hl t ht))).hasGradientAt.hasFDerivAt.comp_hasDerivAt
      t hasDerivAt_lineMap
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (f ∘ l) (fun t => ⟪gradient f (l t), y - x⟫)
    zero_lt_one (fun t ht => (hg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hg t (Ioo_subset_Icc_self ht))
  have hi := h _ (hl t (Ioo_subset_Icc_self ht)) x hx
  rw [show l t - x = t • (y - x) by simp [l, lineMap_apply_module'],
    real_inner_smul_right, inner_sub_left] at hi
  simp only [Function.comp_apply, show l 0 = x by simp [l], show l 1 = y by simp [l],
    sub_zero, div_one] at he
  linarith only [nonneg_of_mul_nonneg_right hi ht.1, he]

theorem strongConvexOn_iff_gradient_strongly_monotone (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : DifferentiableOn ℝ f s) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s,
      m * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := by
  let g (x : H) := f x - m / 2 * ‖x‖ ^ 2
  have hg (x : H) (hx : x ∈ s) := (hd.differentiableAt (hs.mem_nhds hx)).hasFDerivAt.fun_sub
    ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (m / 2))
  have hdg : DifferentiableOn ℝ g s := fun x hx =>
    (hg x hx).differentiableAt.differentiableWithinAt
  have he (x : H) (hx : x ∈ s) (u : H) :
      ⟪gradient g x, u⟫ = ⟪gradient f x, u⟫ - m * ⟪x, u⟫ := by
    rw [inner_gradient_left, inner_gradient_left, show fderiv ℝ g x = _ from (hg x hx).fderiv]
    simp [two_smul]
    ring
  rw [strongConvexOn_iff_convex, convexOn_iff_gradient_monotone hs hc hdg]
  refine forall_congr' fun x => forall_congr' fun hx => forall_congr' fun y =>
    forall_congr' fun hy => ?_
  rw [inner_sub_left, he x hx, he y hy, inner_sub_left, ← real_inner_self_eq_norm_sq (x - y),
    inner_sub_left]
  constructor <;> intro h <;> linarith only [h]

theorem strongConvexOn_iff_gradient_support (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : DifferentiableOn ℝ f s) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ y ∈ s,
      f x + ⟪gradient f x, y - x⟫ + m / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  refine ⟨fun hf _ hx _ hy => add_inner_gradient_add_sq_le_of_strongConvexOn hf hx hy
    (hd.differentiableAt (hs.mem_nhds hx)), fun h => ?_⟩
  apply (strongConvexOn_iff_gradient_strongly_monotone hs hc hd).mpr
  intro x hx y hy
  have hxy := h x hx y hy
  rw [norm_sub_rev, ← neg_sub x y, inner_neg_right] at hxy
  rw [inner_sub_left]
  linarith only [hxy, h y hy x hx]

theorem strongConvexOn_iff_hessian_lower_bound (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : ContDiffOn ℝ 2 f s) :
    StrongConvexOn s m f ↔ ∀ x ∈ s, ∀ d : H,
      m * ‖d‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x d, d⟫ := by
  have hg (x : H) (hx : x ∈ s) : DifferentiableAt ℝ (gradient f) x := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
      (hd.contDiffAt (hs.mem_nhds hx)).fderiv_right (by norm_num)
    exact (InnerProductSpace.toDual ℝ H).symm.differentiableAt.comp x
      (h.differentiableAt one_ne_zero)
  rw [strongConvexOn_iff_gradient_strongly_monotone hs hc (hd.differentiableOn (by simp))]
  constructor
  · intro h x hx d
    have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
    have hder := (hg x hx).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hlim := (hder.inner ℝ (hasDerivAt_const 0 d)).tendsto_slope_zero_right
    simp only [inner_zero_right, zero_add, Function.comp_apply, zero_smul, add_zero,
      smul_eq_mul] at hlim
    apply ge_of_tendsto hlim
    have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ s :=
      hl.continuousAt (hs.mem_nhds (by simpa using hx))
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht'
    have ht0 : 0 < t := ht'
    have hi := h _ ht x hx
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, mul_pow,
      real_inner_smul_right, inner_sub_left] at hi
    rw [le_inv_mul_iff₀ ht0]
    apply le_of_mul_le_mul_left _ ht0
    linarith only [hi]
  intro h x hx y hy
  let l : ℝ → H := lineMap y x
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ s :=
    hc.segment_subset hy hx (lineMap_mem_segment ℝ y x ht)
  let g (t : ℝ) := ⟪gradient f (l t), x - y⟫
  let g' (t : ℝ) := ⟪fderiv ℝ (gradient f) (l t) (x - y), x - y⟫
  have hder (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt g (g' t) t := by
    have hline := (hg _ (hl t ht)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_lineMap (a := y) (b := x))
    simpa only [inner_zero_right, zero_add, Function.comp_apply, g, g', l] using
      hline.inner ℝ (hasDerivAt_const t (x - y))
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope g g' zero_lt_one
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => hder t (Ioo_subset_Icc_self ht))
  refine (h _ (hl t (Ioo_subset_Icc_self ht)) (x - y)).trans_eq ?_
  simpa [g, g', l, inner_sub_left] using he

theorem convexOn_iff_hessian_nonneg (hs : IsOpen s) (hc : Convex ℝ s)
    (hd : ContDiffOn ℝ 2 f s) :
    ConvexOn ℝ s f ↔ ∀ x ∈ s, ∀ d : H, 0 ≤ ⟪fderiv ℝ (gradient f) x d, d⟫ := by
  simpa only [strongConvexOn_zero, zero_mul] using
    (strongConvexOn_iff_hessian_lower_bound (m := 0) hs hc hd)

end Optimlib
