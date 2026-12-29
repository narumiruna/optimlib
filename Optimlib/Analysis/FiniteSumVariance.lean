module

public import Optimlib.Analysis.FiniteSampling
import Mathlib.Analysis.Calculus.LocalExtr.Basic

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimlib

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

structure FiniteSumModel (f : ι → H → ℝ) (L : ℝ≥0) (μ : ℝ) (p : H) : Prop where
  convex : ∀ i, ConvexOn ℝ Set.univ (f i)
  diff : ∀ i, Differentiable ℝ (f i)
  lip : ∀ i, LipschitzWith L (gradient (f i))
  mu_pos : 0 < μ
  mu_le : μ ≤ (L : ℝ)
  strong : StrongConvexOn Set.univ μ (uniformObjective f)
  minimum : ∀ x, uniformObjective f p ≤ uniformObjective f x

noncomputable def componentGradients (f : ι → H → ℝ) (x : H) (i : ι) : H := gradient (f i) x

noncomputable def finiteSumError (f : ι → H → ℝ) (p x : H) : ℝ :=
  uniformObjective f x - uniformObjective f p

noncomputable def tableError (f : ι → H → ℝ) (p : H) (a : ι → H) : ℝ :=
  𝔼 i, ‖a i - gradient (f i) p‖ ^ 2

noncomputable def gradientError (f : ι → H → ℝ) (p x : H) : ℝ :=
  tableError f p (componentGradients f x)

noncomputable def controlVariate (f : ι → H → ℝ) (x : H) (a : ι → H) (i : ι) : H :=
  gradient (f i) x - a i + uniformMean a

namespace FiniteSumModel

variable {f : ι → H → ℝ} {L : ℝ≥0} {μ : ℝ} {p : H} (h : FiniteSumModel f L μ p)
include h

theorem L_pos : 0 < (L : ℝ) := h.mu_pos.trans_le h.mu_le

theorem objective_diff : Differentiable ℝ (uniformObjective f) :=
  fun x => (hasGradientAt_uniformObjective fun i => h.diff i x).differentiableAt

theorem gradient_eq (x : H) : gradient (uniformObjective f) x = uniformMean (componentGradients f x) :=
  (hasGradientAt_uniformObjective fun i => h.diff i x).gradient

theorem gradient_min : gradient (uniformObjective f) p = 0 := by
  have hp := (isMinOn_univ_iff.mpr h.minimum).isLocalMin Filter.univ_mem
  rw [gradient, hp.fderiv_eq_zero, map_zero]

theorem error_nonneg (x : H) : 0 ≤ finiteSumError f p x := sub_nonneg.mpr (h.minimum x)

theorem growth (x : H) : μ / 2 * ‖x - p‖ ^ 2 ≤ finiteSumError f p x := by
  have hb := add_inner_gradient_add_sq_le_of_strongConvexOn h.strong (Set.mem_univ p)
    (Set.mem_univ x) (h.objective_diff p)
  rw [h.gradient_min, inner_zero_left, add_zero] at hb
  exact le_sub_iff_add_le'.mpr hb

theorem inner_lower (x : H) : finiteSumError f p x + μ / 2 * ‖x - p‖ ^ 2 ≤
    ⟪gradient (uniformObjective f) x, x - p⟫ := by
  have hb := add_inner_gradient_add_sq_le_of_strongConvexOn h.strong (Set.mem_univ x)
    (Set.mem_univ p) (h.objective_diff x)
  rw [norm_sub_rev, ← neg_sub x p, inner_neg_right] at hb
  unfold finiteSumError
  linarith only [hb]

private theorem component_error_le (i : ι) (x : H) :
    ‖gradient (f i) x - gradient (f i) p‖ ^ 2 ≤
      2 * (L : ℝ) * (f i x - f i p - ⟪gradient (f i) p, x - p⟫) := by
  let d := gradient (f i) x - gradient (f i) p
  let z := x - (L : ℝ)⁻¹ • d
  have hL := h.L_pos
  have hs := add_inner_gradient_le_of_convexOn (h.convex i) (Set.mem_univ p)
    (Set.mem_univ z) (h.diff i p)
  have hu := descent_lemma (x := x) (y := z) (fun y _ => h.diff i y)
    (h.lip i).lipschitzOnWith
  have hb := hs.trans hu
  rw [show z - p = x - p - (L : ℝ)⁻¹ • d from sub_right_comm _ _ _,
    show z - x = -((L : ℝ)⁻¹ • d) by simp [z], inner_sub_right, inner_neg_right,
    real_inner_smul_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hb
  have he : ⟪gradient (f i) x, d⟫ - ⟪gradient (f i) p, d⟫ = ‖d‖ ^ 2 := by
    rw [← inner_sub_left]
    exact real_inner_self_eq_norm_sq d
  field_simp at hb
  change ‖d‖ ^ 2 ≤ _
  linarith only [hb, he]

theorem gradientError_le (x : H) :
    gradientError f p x ≤ 2 * (L : ℝ) * finiteSumError f p x := by
  have hb := expect_le_expect (s := univ) fun i _ => h.component_error_le i x
  have hm := (h.gradient_eq p).symm.trans h.gradient_min
  unfold componentGradients at hm
  rw [← mul_expect, expect_sub_distrib, expect_sub_distrib, ← uniformMean_inner, hm,
    inner_zero_left, sub_zero] at hb
  exact hb

variable [Nonempty ι]

theorem objective_convex : ConvexOn ℝ Set.univ (uniformObjective f) :=
  convexOn_uniformObjective h.convex

theorem objective_lip : LipschitzWith L (gradient (uniformObjective f)) := by
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [h.gradient_eq, h.gradient_eq, uniformMean, uniformMean, ← smul_sub, ← sum_sub_distrib,
    norm_smul, Real.norm_of_nonneg (by positivity)]
  have hb : ‖∑ i, (componentGradients f x i - componentGradients f y i)‖ ≤
      ∑ _i : ι, (L : ℝ) * ‖x - y‖ :=
    norm_sum_le_of_le _ fun i _ => (h.lip i).norm_sub_le x y
  have hn : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [inv_mul_le_iff₀ hn]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using hb

theorem error_le (x : H) : finiteSumError f p x ≤ (L : ℝ) / 2 * ‖x - p‖ ^ 2 := by
  have hb := descent_lemma (x := p) (y := x) (fun z _ => h.objective_diff z)
    h.objective_lip.lipschitzOnWith
  rw [h.gradient_min, inner_zero_left, add_zero] at hb
  exact sub_le_iff_le_add'.mpr hb

theorem mean_controlVariate (x : H) (a : ι → H) :
    uniformMean (controlVariate f x a) = gradient (uniformObjective f) x := by
  calc
    _ = uniformMean (componentGradients f x) - uniformMean a +
        uniformMean (fun _ : ι => uniformMean a) := by
      simp only [controlVariate, componentGradients, uniformMean, sum_add_distrib,
        sum_sub_distrib, smul_add, smul_sub]
    _ = _ := by rw [uniformMean_const, sub_add_cancel, h.gradient_eq]

private theorem centered_table_le (a : ι → H) :
    (𝔼 i, ‖a i - gradient (f i) p - uniformMean a‖ ^ 2) ≤ tableError f p a := by
  have hm : uniformMean (fun i => a i - gradient (f i) p) = uniformMean a := by
    have he := (h.gradient_eq p).symm.trans h.gradient_min
    rw [show uniformMean (fun i => a i - gradient (f i) p) =
        uniformMean a - uniformMean (componentGradients f p) by
          rw [uniformMean, sum_sub_distrib, smul_sub]; rfl, he, sub_zero]
  simp only [norm_sub_sq_real _ (uniformMean a), expect_add_distrib, expect_sub_distrib,
    ← mul_expect, ← uniformMean_inner, hm, real_inner_self_eq_norm_sq, Fintype.expect_const]
  unfold tableError
  linarith only [sq_nonneg ‖uniformMean a‖]

theorem expect_controlVariate_sq_le (x : H) (a : ι → H) :
    (𝔼 i, ‖controlVariate f x a i‖ ^ 2) ≤ 2 * gradientError f p x + 2 * tableError f p a := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.centered_table_le a)
    (by norm_num : (0 : ℝ) ≤ 2)))
  unfold gradientError tableError componentGradients
  rw [mul_expect, mul_expect, ← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  let u := gradient (f i) x - gradient (f i) p
  let v := a i - gradient (f i) p - uniformMean a
  rw [show controlVariate f x a i = u - v by unfold controlVariate u v; abel]
  change ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2
  have hb := sq_nonneg ‖u + v‖
  rw [norm_add_sq_real] at hb
  rw [norm_sub_sq_real]
  linarith only [hb]

variable {N : ℕ} {k : Fin N} {X : (Fin N → ι) → H} {A : (Fin N → ι) → ι → H}

theorem resampleMean_controlVariate (hx : PrefixAdapted k.val X) (ha : PrefixAdapted k.val A)
    (ω : Fin N → ι) : resampleMean k (fun η => controlVariate f (X η) (A η) (η k)) ω =
      gradient (uniformObjective f) (X ω) := by
  simp only [resampleMean, hx.update, ha.update, Function.update_self]
  exact h.mean_controlVariate (X ω) (A ω)

theorem resampleMean_controlVariate_sq_le (hx : PrefixAdapted k.val X)
    (ha : PrefixAdapted k.val A) (ω : Fin N → ι) :
    resampleMean k (fun η => ‖controlVariate f (X η) (A η) (η k)‖ ^ 2) ω ≤
      2 * gradientError f p (X ω) + 2 * tableError f p (A ω) := by
  simp only [resampleMean_real, hx.update, ha.update, Function.update_self]
  exact h.expect_controlVariate_sq_le (X ω) (A ω)

end FiniteSumModel

end Optimlib
