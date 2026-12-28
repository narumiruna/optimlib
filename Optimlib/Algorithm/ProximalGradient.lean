/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Analysis.Convergence
public import Optimlib.Analysis.Descent

/-!
# Proximal gradient descent

The forward step uses the gradient of `f`. The backward step applies the proximal map
of `g`. The starting point need not be in the effective domain of `g`: all objective
comparisons use only the new point and a feasible reference point.
-/

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} {f : H → ℝ} {g : H → EReal}

/-- The real value of `f + g` on the effective domain of a proper `g`. -/
noncomputable def compositeValue (f : H → ℝ) (g : H → EReal) (x : H) : ℝ :=
  f x + (g x).toReal

variable [NormedAddCommGroup H]

/-- Convexity of the extended term's epigraph gives convexity of the real objective
on its effective domain. -/
theorem convexOn_compositeValue [NormedSpace ℝ H] (hc : ConvexOn ℝ Set.univ f)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) :
    ConvexOn ℝ (effectiveDomain g) (compositeValue f g) := by
  have he {x y : H} (hx : x ∈ effectiveDomain g) (hy : y ∈ effectiveDomain g)
      {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      g (a • x + b • y) ≤ (↑(a • (g x).toReal + b • (g y).toReal) : EReal) :=
    hgc (x := (x, (g x).toReal)) (hg.coe_toReal hx).ge
      (y := (y, (g y).toReal)) (hg.coe_toReal hy).ge ha hb hab
  have hs : Convex ℝ (effectiveDomain g) := fun _ hx _ hy _ _ ha hb hab =>
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (he hx hy ha hb hab)
  refine (hc.subset (Set.subset_univ _) hs).add (g := fun x => (g x).toReal) ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (he hx hy ha hb hab) (hg.ne_bot _) (EReal.coe_ne_top _)

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
variable {a b p : H} {x : ℕ → H} {t : ℝ} {L : ℝ≥0}

/-- One forward–backward step bounds the new gap by the decrease of a squared-distance
potential. The comparison point `p` can be any point of the effective domain. -/
theorem proximalGradient_step_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hp : p ∈ effectiveDomain g)
    (hstep : b = prox g t (a - t • gradient f a)) :
    compositeValue f g b - compositeValue f g p ≤ (‖a - p‖ ^ 2 - ‖b - p‖ ^ 2) / (2 * t) := by
  have hs := (prox_eq_iff hg hgc hgl ht _ _).mp hstep.symm
  have h := hs.2.2 p
  rw [← hg.coe_toReal hs.1, ← hg.coe_toReal hp, ← EReal.coe_add, EReal.coe_le_coe_iff,
    real_inner_smul_left, sub_right_comm, inner_sub_left, real_inner_smul_left] at h
  have hsub := mul_le_mul_of_nonneg_left h ht.le
  rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul,
    ← neg_sub b a, inner_neg_left] at hsub
  have hu := descent_lemma (x := a) (y := b) (fun z _ => hd z) hlip.lipschitzOnWith
  have hl := add_inner_gradient_le_of_convexOn hc (Set.mem_univ a) (Set.mem_univ p) (hd a)
  rw [le_div_iff₀ (by positivity), norm_sub_rev a p, norm_sub_rev b p,
    ← sub_add_sub_cancel p b a, add_comm (p - b), norm_add_sq_real]
  simp only [compositeValue, inner_sub_right] at hsub hu hl ⊢
  linarith only [hsub, mul_le_mul_of_nonneg_left hu ht.le, mul_le_mul_of_nonneg_left hl ht.le,
    mul_le_mul_of_nonneg_right hLt (sq_nonneg ‖b - a‖)]

/-- Every positive iterate is feasible, even if the initial point is not. -/
theorem proximalGradient_mem (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t)
    (hstep : ∀ i, x (i + 1) = prox g t (x i - t • gradient f (x i)))
    {k : ℕ} (hk : 0 < k) : x k ∈ effectiveDomain g := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hstep]
  exact (prox_mem_convexSubdiff hg hgc hgl ht _).1

/-- After `k > 0` forward–backward steps the last objective gap to a minimizer is at
most `‖x₀ - p‖² / (2tk)`. Monotonicity is used only from index one onwards. -/
theorem proximalGradient_gap_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    (hstep : ∀ i, x (i + 1) = prox g t (x i - t • gradient f (x i)))
    {k : ℕ} (hk : 0 < k) :
    compositeValue f g (x k) - compositeValue f g p ≤ ‖x 0 - p‖ ^ 2 / (2 * t * k) := by
  let F := compositeValue f g
  have hanti : Antitone fun i => F (x (i + 1)) := by
    apply antitone_nat_of_succ_le
    intro i
    have h := proximalGradient_step_le hc hd hlip hg hgc hgl ht hLt
      (proximalGradient_mem hg hgc hgl ht hstep (Nat.succ_pos i)) (hstep (i + 1))
    rw [sub_self, norm_zero, zero_pow (by decide)] at h
    exact sub_nonpos.mp (h.trans (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (sq_nonneg _)) (by positivity)))
  obtain ⟨i, hi, h⟩ := exists_le_div_of_telescope
    (e := fun i => F (x (i + 1)) - F p) (v := fun i => ‖x i - p‖ ^ 2 / (2 * t))
    (b := 0) hk (by positivity) (fun i _ => by
      rw [← sub_div]
      exact proximalGradient_step_le hc hd hlip hg hgc hgl ht hLt hp.1 (hstep i))
  rw [sub_zero, div_div] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact (sub_le_sub_right (hanti (Nat.le_of_lt_succ hi)) _).trans h

/-! ## The proximal point method -/

private theorem gradient_zero : gradient (fun _ : H => (0 : ℝ)) = fun _ => 0 :=
  funext fun x => (hasGradientAt_const x (0 : ℝ)).gradient

private theorem lipschitzWith_gradient_zero :
    LipschitzWith 0 (gradient (fun _ : H => (0 : ℝ))) := by
  rw [gradient_zero]
  exact LipschitzWith.const _

/-- With no smooth term, every positive step length gives the proximal point bound. -/
theorem proximalPoint_step_le (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (hp : p ∈ effectiveDomain g)
    (hstep : b = prox g t a) :
    (g b).toReal - (g p).toReal ≤ (‖a - p‖ ^ 2 - ‖b - p‖ ^ 2) / (2 * t) := by
  simpa only [compositeValue, zero_add] using proximalGradient_step_le
    (convexOn_const 0 convex_univ) (differentiable_const _) lipschitzWith_gradient_zero
    hg hgc hgl ht (by simp) hp
    (a := a) (b := b) (by simpa only [gradient_zero, smul_zero, sub_zero] using hstep)

/-- The proximal point method has a last-iterate gap bound for any positive fixed `t`. -/
theorem proximalPoint_gap_le (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (hp : IsMinOn g Set.univ p)
    (hstep : ∀ i, x (i + 1) = prox g t (x i)) {k : ℕ} (hk : 0 < k) :
    (g (x k)).toReal - (g p).toReal ≤ ‖x 0 - p‖ ^ 2 / (2 * t * k) := by
  have hmin : p ∈ minimizers (compositeValue (fun _ => 0) g) (effectiveDomain g) := by
    refine ⟨((zero_mem_convexSubdiff_iff hg p).mpr hp).1, isMinOn_iff.mpr fun y hy => ?_⟩
    simpa only [compositeValue, zero_add] using
      EReal.toReal_le_toReal (isMinOn_univ_iff.mp hp y) (hg.ne_bot p) hy
  simpa only [compositeValue, zero_add] using proximalGradient_gap_le
    (convexOn_const 0 convex_univ) (differentiable_const _) lipschitzWith_gradient_zero
    hg hgc hgl ht (by simp) hmin
    (x := x) (by simpa only [gradient_zero, smul_zero, sub_zero] using hstep) hk

/-! ## Smooth gradient descent -/

theorem isProperFunction_zero (H : Type*) [Nonempty H] :
    IsProperFunction (fun _ : H => (0 : EReal)) := by
  obtain ⟨x⟩ := ‹Nonempty H›
  exact ⟨fun _ => EReal.zero_ne_bot, x, EReal.zero_ne_top⟩

theorem convex_realEpigraph_zero (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    Convex ℝ (realEpigraph (fun _ : H => (0 : EReal))) := by
  simpa only [realEpigraph, Set.mem_univ, true_and, EReal.coe_nonneg] using
    (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := H))).convex_epigraph

/-- With no nonsmooth term, the backward step is the identity. -/
theorem prox_zero (ht : 0 < t) (a : H) : prox (fun _ : H => 0) t a = a := by
  rw [prox_eq_iff (isProperFunction_zero H) (convex_realEpigraph_zero H)
    lowerSemicontinuous_const ht, sub_self, smul_zero,
    zero_mem_convexSubdiff_iff (isProperFunction_zero H)]
  exact isMinOn_univ_iff.mpr fun _ => le_rfl

/-- The forward–backward potential bound with the nonsmooth term set to zero. -/
theorem gradientDescent_step_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (p : H) (hstep : b = a - t • gradient f a) :
    f b - f p ≤ (‖a - p‖ ^ 2 - ‖b - p‖ ^ 2) / (2 * t) := by
  simpa only [compositeValue, EReal.toReal_zero, add_zero] using
    proximalGradient_step_le hc hd hlip (isProperFunction_zero H) (convex_realEpigraph_zero H)
      lowerSemicontinuous_const ht hLt (p := p) EReal.zero_ne_top (a := a) (b := b)
      (by rw [prox_zero ht, hstep])

/-- Gradient descent with any positive step length satisfying `L * t ≤ 1`. -/
theorem gradientDescent_gap_le_of_mul_le_one (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f)) (ht : 0 < t)
    (hLt : (L : ℝ) * t ≤ 1) (hp : p ∈ minimizers f Set.univ)
    (hstep : ∀ i, x (i + 1) = x i - t • gradient f (x i)) {k : ℕ} (hk : 0 < k) :
    f (x k) - f p ≤ ‖x 0 - p‖ ^ 2 / (2 * t * k) := by
  have hmin : p ∈ minimizers (compositeValue f (fun _ => 0))
      (effectiveDomain (fun _ => 0)) := by
    simpa [mem_minimizers_iff, isMinOn_iff, compositeValue, effectiveDomain] using hp
  simpa only [compositeValue, EReal.toReal_zero, add_zero] using
    proximalGradient_gap_le hc hd hlip (isProperFunction_zero H) (convex_realEpigraph_zero H)
      lowerSemicontinuous_const ht hLt hmin (x := x) (fun i => by rw [prox_zero ht, hstep]) hk

end Optimlib
