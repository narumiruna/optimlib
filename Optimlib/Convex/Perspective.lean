/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Perspectives of convex functions

The scale is strictly positive. Neither the quadratic-over-linear function nor
relative entropy is extended to the boundary here.
-/

public section

set_option autoImplicit false

namespace Optimlib

section Perspective

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {S : Set X} {f : X → ℝ}

/-- Positive scales that put the normalized point in `S`. -/
def perspectiveDomain (S : Set X) : Set (X × ℝ) :=
  {p | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S}

/-- The perspective of `f`, to be used on `perspectiveDomain S` for the domain `S` of `f`. -/
noncomputable def perspective (f : X → ℝ) (p : X × ℝ) : ℝ :=
  p.2 * f (p.2⁻¹ • p.1)

@[simp] theorem mem_perspectiveDomain {p : X × ℝ} :
    p ∈ perspectiveDomain S ↔ 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ S := Iff.rfl

@[simp] theorem perspective_one (f : X → ℝ) (x : X) : perspective f (x, 1) = f x := by
  simp [perspective]

/-- Normalizing the mixture changes its weights in proportion to the two scales. -/
private theorem perspective_weights (x y : X) {s t a b : ℝ} (hs : 0 < s) (ht : 0 < t)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let d := a * s + b * t
    let u := a * s / d
    let v := b * t / d
    0 < d ∧ 0 ≤ u ∧ 0 ≤ v ∧ u + v = 1 ∧
      d⁻¹ • (a • x + b • y) = u • (s⁻¹ • x) + v • (t⁻¹ • y) := by
  intro d u v
  have hd : 0 < d := (convex_Ioi (𝕜 := ℝ) (0 : ℝ)) hs ht ha hb hab
  have huv : u + v = 1 := by
    unfold u v
    rw [← add_div, div_self hd.ne']
  refine ⟨hd, div_nonneg (mul_nonneg ha hs.le) hd.le,
    div_nonneg (mul_nonneg hb ht.le) hd.le, huv, ?_⟩
  have cancel (c r : ℝ) (z : X) (hr : 0 < r) :
      (c * r / d) • (r⁻¹ • z) = d⁻¹ • (c • z) := by
    rw [smul_smul, smul_smul, div_mul_eq_mul_div, mul_inv_cancel_right₀ hr.ne', inv_mul_eq_div]
  rw [smul_add, cancel a s x hs, cancel b t y ht]

/-- The domain of a perspective is convex whenever the original domain is convex. -/
theorem convex_perspectiveDomain (hS : Convex ℝ S) : Convex ℝ (perspectiveDomain S) := by
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  obtain ⟨hd, hu, hv, huv, hmix⟩ := perspective_weights x y hx.1 hy.1 ha hb hab
  refine ⟨hd, ?_⟩
  change (a * s + b * t)⁻¹ • (a • x + b • y) ∈ S
  rw [hmix]
  exact hS hx.2 hy.2 hu hv huv

/-- Convexity of the perspective holds jointly in the point and the positive scale. -/
theorem convexOn_perspective (hf : ConvexOn ℝ S f) :
    ConvexOn ℝ (perspectiveDomain S) (perspective f) := by
  refine ⟨convex_perspectiveDomain hf.1, ?_⟩
  rintro ⟨x, s⟩ hx ⟨y, t⟩ hy a b ha hb hab
  obtain ⟨hd, hu, hv, huv, hmix⟩ := perspective_weights x y hx.1 hy.1 ha hb hab
  change (a * s + b * t) * f ((a * s + b * t)⁻¹ • (a • x + b • y)) ≤
    a * (s * f (s⁻¹ • x)) + b * (t * f (t⁻¹ • y))
  rw [hmix]
  refine (mul_le_mul_of_nonneg_left (hf.2 hx.2 hy.2 hu hv huv) hd.le).trans_eq ?_
  simp only [smul_eq_mul, mul_add, ← mul_assoc, mul_div_cancel₀ _ hd.ne']

end Perspective

/-- The perspective of the squared norm is quadratic-over-linear at positive scale. -/
theorem perspective_norm_sq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) {t : ℝ} (ht : 0 < t) :
    perspective (fun y : E => ‖y‖ ^ 2) (x, t) = ‖x‖ ^ 2 / t := by
  change t * ‖t⁻¹ • x‖ ^ 2 = _
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), inv_mul_eq_div, div_pow]
  field_simp

/-- Joint convexity of quadratic-over-linear for any real seminormed space. -/
theorem convexOn_norm_sq_div (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    ConvexOn ℝ {p : E × ℝ | 0 < p.2} (fun p => ‖p.1‖ ^ 2 / p.2) := by
  have hf : ConvexOn ℝ Set.univ (fun x : E => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  have h := convexOn_perspective hf
  simp only [perspectiveDomain, Set.mem_univ, and_true] at h
  exact h.congr fun p hp => perspective_norm_sq p.1 hp

/-- The perspective of negative log gives the relative entropy term, with scale `t`. -/
theorem perspective_neg_log {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    perspective (-Real.log) (x, t) = t * Real.log (t / x) := by
  change t * -Real.log (t⁻¹ * x) = _
  rw [inv_mul_eq_div, Real.log_div hx.ne' ht.ne', Real.log_div ht.ne' hx.ne', neg_sub]

/-- Joint convexity of relative entropy on the positive quadrant. -/
theorem convexOn_mul_log_div :
    ConvexOn ℝ {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} (fun p => p.2 * Real.log (p.2 / p.1)) := by
  have h := convexOn_perspective strictConcaveOn_log_Ioi.concaveOn.neg
  have hd : perspectiveDomain (Set.Ioi (0 : ℝ)) = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
    ext p
    simp only [mem_perspectiveDomain, Set.mem_Ioi, Set.mem_ofPred_eq, smul_eq_mul, inv_mul_eq_div]
    exact ⟨fun h => ⟨(div_pos_iff_of_pos_right h.1).mp h.2, h.1⟩,
      fun h => ⟨h.2, div_pos h.1 h.2⟩⟩
  rw [hd] at h
  exact h.congr fun _ hp => perspective_neg_log hp.1 hp.2

end Optimlib
