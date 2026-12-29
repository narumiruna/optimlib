/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Analysis.SelfConcordance
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Damped Newton steps for a self-concordant objective

Integrate the directional gradient bound up to `1 / (1 + λ)`. A finite lower bound
on the feasible slice then bounds the length of any prefix with decrement above
`η > 0`. The steps use this specific damping rule, not an Armijo line search.
-/

public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.HasLocalHessian

/-- Integrate the directional Taylor estimate by comparison with a logarithmic primitive.
The formula also covers `r = 0`: we only divide by `1 + r` and `1 - t * r`. -/
private theorem integrate_decrease {r : ℝ} (hr : 0 ≤ r) {g g' : ℝ → ℝ}
    (hg : ∀ t : ℝ, 0 ≤ t → t * r < 1 → HasDerivAt g (g' t) t)
    (hb : ∀ t : ℝ, 0 ≤ t → t * r < 1 →
      g' t + r ^ 2 - t * r ^ 2 ≤ (t * r) ^ 2 / (1 - t * r) * r) :
    g (1 / (1 + r)) ≤ g 0 - (r - Real.log (1 + r)) := by
  let α := 1 / (1 + r)
  have hα : 0 ≤ α := by unfold α; positivity
  have hstep (t : ℝ) (ht : t ∈ Icc 0 α) : t * r < 1 := by
    refine (mul_le_mul_of_nonneg_right ht.2 hr).trans_lt ?_
    dsimp [α]
    field_simp
    linarith
  let b (t : ℝ) := -Real.log (1 - t * r) - t * (r * (1 + r)) - g t
  let b' (t : ℝ) := r / (1 - t * r) - r * (1 + r) - g' t
  have hd (t : ℝ) (ht : t ∈ Icc 0 α) : HasDerivAt b (b' t) t := by
    have h := hstep t ht
    have hs : HasDerivAt (fun s => 1 - s * r) (-r) t := by
      simpa using ((hasDerivAt_id' t).mul_const r).const_sub 1
    simpa [b, b', neg_div] using (((hs.log (sub_pos.mpr h).ne').fun_neg.fun_sub
      ((hasDerivAt_id' t).mul_const (r * (1 + r)))).fun_sub (hg t ht.1 h))
  have hm : MonotoneOn b (Icc 0 α) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := b') (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    have ht' := interior_subset ht
    have h := hstep t ht'
    have hs := sub_pos.mpr h
    have he : r / (1 - t * r) - r * (1 + r) =
        (t * r) ^ 2 / (1 - t * r) * r - r ^ 2 + t * r ^ 2 := by
      simp only [div_eq_mul_inv]
      linear_combination (r + t * r ^ 2) * mul_inv_cancel₀ hs.ne'
    unfold b'
    rw [he]
    linarith only [hb t ht'.1 h]
  have h := hm (left_mem_Icc.mpr hα) (right_mem_Icc.mpr hα) hα
  have h₁ : 1 - α * r = (1 + r)⁻¹ := by unfold α; field_simp; ring
  have h₂ : α * (r * (1 + r)) = r := by unfold α; field_simp
  simp only [b, zero_mul, sub_zero, Real.log_one, h₁, Real.log_inv] at h
  rw [h₂] at h
  change g α ≤ _
  linarith only [h]

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {D : Set E} {f : E → ℝ} {H : E → E →L[ℝ] E} {A : E →L[ℝ] F}
  (hf : HasLocalHessian D f H)

include hf in
/-- Damping preserves both the domain and the affine slice. The decrease is at
least `λ - log (1 + λ)`, without any upper bound on the initial decrement. -/
theorem damped_step (hm : MixedSelfConcordantOn D H) (hp : HessianPosOn D H)
    (hD : DikinOn D H) {x d : E} {w : F} (hx : x ∈ D)
    (hd : EqualityNewtonDirection A (H x) (gradient f x) d w) :
    let r := localNorm (H x) d
    let y := x + (1 / (1 + r)) • d
    y ∈ D ∧ A y = A x ∧ f y ≤ f x - (r - Real.log (1 + r)) := by
  intro r y
  have hr : 0 ≤ r := localNorm_nonneg _ _
  have hnorm (t : ℝ) (ht : 0 ≤ t) : localNorm (H x) (t • d) = t * r := by
    rw [localNorm_smul, abs_of_nonneg ht]
  have hmem (t : ℝ) (ht : 0 ≤ t) (hs : t * r < 1) : x + t • d ∈ D :=
    hD x hx _ ((hnorm t ht).trans_lt hs)
  refine ⟨hmem _ (by positivity) (by field_simp; linarith), hd.feasible rfl _, ?_⟩
  let g (t : ℝ) := f (x + t • d)
  let g' (t : ℝ) := ⟪gradient f (x + t • d), d⟫
  have hg (t : ℝ) (ht : 0 ≤ t) (hs : t * r < 1) : HasDerivAt g (g' t) t := by
    have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
      simpa using ((hasDerivAt_id' t).smul_const d).const_add x
    exact (hf.hasGradientAt (hmem t ht hs)).hasFDerivAt.comp_hasDerivAt t hl
  suffices h : g (1 / (1 + r)) ≤ g 0 - (r - Real.log (1 + r)) by simpa [g, y] using h
  apply integrate_decrease hr hg
  intro t ht hs
  have h := hf.taylor hm hp hx (hmem t ht hs) ((hnorm t ht).trans_lt hs) d
  rw [inner_sub_left, inner_sub_left, hd.inner_eq, sub_neg_eq_add, map_smul, real_inner_smul_left,
    ← hf.localNorm_sq hx, hnorm t ht] at h
  exact (le_abs_self _).trans h

private theorem decrease_mono {η r : ℝ} (hη : 0 < η) (hr : η < r) :
    η - Real.log (1 + η) ≤ r - Real.log (1 + r) := by
  have hr' := hη.trans hr
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + r) / (1 + η) by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at h
  have he : (1 + r) / (1 + η) - 1 ≤ r - η := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]
    nlinarith [mul_lt_mul_of_pos_right hr hη]
  linarith only [h, he]

include hf in
/-- Number of consecutive damped steps before reaching decrement at most `η`.
Domain membership is assumed only at the start. The bound `lower` need not be attained. -/
theorem damped_steps_le (hm : MixedSelfConcordantOn D H) (hp : HessianPosOn D H)
    (hD : DikinOn D H) {x : ℕ → E} (hx : x 0 ∈ D) {lower η : ℝ}
    (hl : ∀ y ∈ D, A y = A (x 0) → lower ≤ f y) (hη : 0 < η) {n : ℕ}
    (hsteps : ∀ i < n, ∃ d w, EqualityNewtonDirection A (H (x i)) (gradient f (x i)) d w ∧
      η < localNorm (H (x i)) d ∧
      x (i + 1) = x i + (1 / (1 + localNorm (H (x i)) d)) • d) :
    (n : ℝ) ≤ (f (x 0) - lower) / (η - Real.log (1 + η)) := by
  have hprefix : x n ∈ D ∧ A (x n) = A (x 0) ∧
      f (x n) ≤ f (x 0) - n * (η - Real.log (1 + η)) := by
    induction n with
    | zero => simp [hx]
    | succ n ih =>
      obtain ⟨hn, ha, hf'⟩ := ih (fun i hi => hsteps i (Nat.lt_succ_of_lt hi))
      obtain ⟨d, w, hd, hr, he⟩ := hsteps n (Nat.lt_succ_self n)
      obtain ⟨hy, heq, hdec⟩ := hf.damped_step hm hp hD hn hd
      rw [he]
      refine ⟨hy, heq.trans ha, ?_⟩
      push_cast
      linarith only [hf', hdec, decrease_mono hη hr]
  have hpos : 0 < η - Real.log (1 + η) := by
    linarith only [Real.log_lt_sub_one_of_pos (show 0 < 1 + η by positivity) (by linarith)]
  rw [le_div_iff₀ hpos]
  linarith only [hl _ hprefix.1 hprefix.2.1, hprefix.2.2]

end Optimlib.HasLocalHessian
