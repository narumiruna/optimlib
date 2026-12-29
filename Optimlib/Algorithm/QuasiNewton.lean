/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Wolfe
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Secant updates for quasi-Newton methods

Positive curvature preserves positive definiteness for direct BFGS and inverse
DFP. Weak Wolfe curvature suffices to obtain it. Guarded SR1 instead controls
the size of the correction and need not preserve positive definiteness.
-/

@[expose] public section

set_option autoImplicit false

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A symmetric, strictly positive definite Hessian or inverse Hessian model. -/
structure QuasiNewtonSPD (B : E →L[ℝ] E) : Prop where
  symm : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫
  pos : ∀ u, u ≠ 0 → 0 < ⟪B u, u⟫

variable {B : E →L[ℝ] E} {s y : E}

/-- A positive definite model gives a unique solution for every right-hand side
in finite dimension. -/
theorem QuasiNewtonSPD.existsUnique_solve [FiniteDimensional ℝ E]
    (hB : QuasiNewtonSPD B) (r : E) : ∃! p, B p = r := by
  have hi : Function.Injective B.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    change B z = 0 at hz
    by_contra hn
    exact (hB.pos z hn).ne' (by rw [hz, inner_zero_left])
  obtain ⟨p, hp⟩ := LinearMap.injective_iff_surjective.mp hi r
  exact ⟨p, hp, fun q hq => hi (hq.trans hp.symm)⟩

/-- A solution of the model equation is a descent direction at a nonzero gradient. -/
theorem QuasiNewtonSPD.descent (hB : QuasiNewtonSPD B) {g p : E} (hg : g ≠ 0)
    (hp : B p = -g) : ⟪g, p⟫ < 0 := by
  have hn : p ≠ 0 := fun h => (neg_ne_zero.mpr hg) (by rw [← hp, h, map_zero])
  have h := hB.pos p hn
  rw [hp, inner_neg_left] at h
  exact neg_pos.mp h

/-- Direct BFGS update with displacement `s` and gradient difference `y`. -/
noncomputable def bfgs (B : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  B - ⟪s, B s⟫⁻¹ • rankOne ℝ (B s) (B s) + ⟪s, y⟫⁻¹ • rankOne ℝ y y

/-- Action of the two rank-one corrections on a vector. -/
theorem bfgs_apply (B : E →L[ℝ] E) (s y z : E) :
    bfgs B s y z = B z - (⟪B s, z⟫ / ⟪s, B s⟫) • B s + (⟪y, z⟫ / ⟪s, y⟫) • y := by
  simp [bfgs, smul_smul, inv_mul_eq_div]

/-- The denominator for the removed component is positive for a valid secant pair. -/
theorem bfgs_denom_pos (hB : QuasiNewtonSPD B) (hsy : 0 < ⟪s, y⟫) :
    0 < ⟪s, B s⟫ := by
  rw [real_inner_comm]
  exact hB.pos s fun h => by simp [h] at hsy

/-- Positive curvature makes both divisions valid and enforces the secant equation. -/
theorem bfgs_secant (hB : QuasiNewtonSPD B) (hsy : 0 < ⟪s, y⟫) : bfgs B s y s = y := by
  have hbs := bfgs_denom_pos hB hsy
  rw [bfgs_apply, real_inner_comm s (B s), real_inner_comm s y, div_self hbs.ne',
    div_self hsy.ne', one_smul, one_smul, sub_self, zero_add]

/-- BFGS preserves symmetry and positive definiteness under positive curvature. -/
theorem bfgs_spd (hB : QuasiNewtonSPD B) (hsy : 0 < ⟪s, y⟫) :
    QuasiNewtonSPD (bfgs B s y) := by
  have hbs := bfgs_denom_pos hB hsy
  constructor
  · intro u v
    rw [bfgs_apply, bfgs_apply, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, hB.symm u v, real_inner_comm (B s) u, real_inner_comm y u]
    ring
  intro z hz
  -- Remove the component of z along s in the B inner product.
  let r := ⟪B s, z⟫ / ⟪s, B s⟫
  let w := z - r • s
  have horth : ⟪B w, s⟫ = 0 := by
    rw [hB.symm]
    unfold w r
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (B s) z,
      div_mul_cancel₀ _ hbs.ne', sub_self]
  have he : ⟪B w, w⟫ = ⟪B w, z⟫ := by
    change ⟪B w, z - r • s⟫ = _
    rw [inner_sub_right, real_inner_smul_right, horth, mul_zero, sub_zero]
  have hu : bfgs B s y z = B w + (⟪y, z⟫ / ⟪s, y⟫) • y := by
    simp only [bfgs_apply, w, r, map_sub, map_smul]
  rw [hu, inner_add_left, ← he, real_inner_smul_left, div_mul_eq_mul_div, ← sq]
  by_cases hw : w = 0
  · have heq : z = r • s := sub_eq_zero.mp hw
    have hr : r ≠ 0 := fun h => hz (by rw [heq, h, zero_smul])
    have hy : ⟪y, z⟫ ≠ 0 := by
      rw [heq, real_inner_smul_right, real_inner_comm s y]
      exact mul_ne_zero hr hsy.ne'
    rw [hw, map_zero, inner_zero_left, zero_add]
    exact div_pos (sq_pos_of_ne_zero hy) hsy
  · exact add_pos_of_pos_of_nonneg (hB.pos w hw) (div_nonneg (sq_nonneg _) hsy.le)

/-- Weak curvature alone suffices for BFGS: the update satisfies the secant equation,
stays positive definite and gives a unique next direction, strictly downhill if
the new gradient is nonzero. Both gradient values are certified at their points. -/
theorem bfgs_of_wolfe [FiniteDimensional ℝ E] {f : E → ℝ} {x d g g' : E} {c₂ t : ℝ}
    (hB : QuasiNewtonSPD B) (hx : HasGradientAt f g x) (hx' : HasGradientAt f g' (x + t • d))
    (ht : 0 < t) (hdir : ⟪gradient f x, d⟫ < 0) (_hc : 0 < c₂) (hc' : c₂ < 1)
    (hcurv : c₂ * ⟪gradient f x, d⟫ ≤ ⟪gradient f (x + t • d), d⟫) :
    let s := t • d
    let y := g' - g
    let U := bfgs B s y
    0 < ⟪s, y⟫ ∧ U s = y ∧ QuasiNewtonSPD U ∧ (∃! p, U p = -g') ∧
      (g' ≠ 0 → ∀ p, U p = -g' → ⟪g', p⟫ < 0) := by
  intro s y U
  rw [hx.gradient, hx'.gradient] at hcurv
  rw [hx.gradient] at hdir
  have hsy : 0 < ⟪s, y⟫ := by
    unfold s y
    rw [real_inner_smul_left, real_inner_comm (g' - g) d, inner_sub_left]
    refine mul_pos ht (sub_pos.mpr (lt_of_lt_of_le ?_ hcurv))
    simpa using mul_lt_mul_of_neg_right hc' hdir
  have hU := bfgs_spd hB hsy
  exact ⟨hsy, bfgs_secant hB hsy, hU, hU.existsUnique_solve (-g'), fun hg _ => hU.descent hg⟩

/-- Inverse DFP interchanges the roles of the secant pair in the direct update. -/
noncomputable def inverseDFP (H : E →L[ℝ] E) (s y : E) : E →L[ℝ] E :=
  bfgs H y s

/-- The inverse DFP update satisfies the inverse secant equation and sends a
negative nonzero gradient to a descent direction. -/
theorem inverseDFP_spec {H : E →L[ℝ] E} (hH : QuasiNewtonSPD H) (hsy : 0 < ⟪s, y⟫) :
    let U := inverseDFP H s y
    U y = s ∧ QuasiNewtonSPD U ∧ ∀ g, g ≠ 0 → ⟪g, -(U g)⟫ < 0 := by
  intro U
  rw [real_inner_comm] at hsy
  have hU : QuasiNewtonSPD U := bfgs_spd hH hsy
  refine ⟨bfgs_secant hH hsy, hU, fun g hg => ?_⟩
  rw [inner_neg_right, real_inner_comm]
  exact neg_neg_of_pos (hU.pos g hg)

/-- SR1 requires a nondegenerate secant residual `v` and a safe angle with `s`. -/
structure SR1Guard (v s : E) (δ : ℝ) : Prop where
  pos : 0 < δ
  lt_one : δ < 1
  residual_ne : v ≠ 0
  step_ne : s ≠ 0
  angle : δ * ‖v‖ * ‖s‖ ≤ |⟪v, s⟫|

/-- Guarded symmetric rank-one update; failed tests leave the operator unchanged. -/
noncomputable def sr1 (B : E →L[ℝ] E) (s y : E) (δ : ℝ) : E →L[ℝ] E := by
  classical
  let v := y - B s
  exact if SR1Guard v s δ then B + ⟪v, s⟫⁻¹ • rankOne ℝ v v else B

variable {δ : ℝ}

/-- A failed SR1 guard skips the correction. -/
theorem sr1_skip (h : ¬ SR1Guard (y - B s) s δ) : sr1 B s y δ = B := by
  simp [sr1, h]

/-- An accepted SR1 correction is symmetric, enforces the secant equation and
has a bounded operator norm. The guard allows either sign of the denominator. -/
theorem sr1_guarded (hB : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫) (h : SR1Guard (y - B s) s δ) :
    let v := y - B s
    let U := sr1 B s y δ
    U = B + ⟪v, s⟫⁻¹ • rankOne ℝ v v ∧
      (∀ u w, ⟪U u, w⟫ = ⟪u, U w⟫) ∧ U s = y ∧ ‖U - B‖ ≤ ‖v‖ / (δ * ‖s‖) := by
  intro v U
  have hs := norm_pos_iff.mpr h.step_ne
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr h.residual_ne
  have hden : 0 < |⟪v, s⟫| := (mul_pos (mul_pos h.pos hv) hs).trans_le h.angle
  have he : U = B + ⟪v, s⟫⁻¹ • rankOne ℝ v v := by simp [U, v, sr1, h]
  refine ⟨he, ?_, ?_, ?_⟩
  · intro u w
    rw [he]
    change ⟪B u + ⟪v, s⟫⁻¹ • (⟪v, u⟫ • v), w⟫ = ⟪u, B w + ⟪v, s⟫⁻¹ • (⟪v, w⟫ • v)⟫
    rw [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, hB, real_inner_comm v u]
    ring
  · rw [he]
    change B s + ⟪v, s⟫⁻¹ • (⟪v, s⟫ • v) = y
    rw [smul_smul, inv_mul_cancel₀ (abs_pos.mp hden), one_smul]
    exact add_sub_cancel _ _
  · rw [he, add_sub_cancel_left, norm_smul, norm_rankOne, norm_inv, Real.norm_eq_abs,
      inv_mul_eq_div, div_le_div_iff₀ hden (mul_pos h.pos hs)]
    have ha : δ * ‖v‖ * ‖s‖ ≤ |⟪v, s⟫| := h.angle
    linarith only [mul_le_mul_of_nonneg_left ha hv.le]

end Optimlib
