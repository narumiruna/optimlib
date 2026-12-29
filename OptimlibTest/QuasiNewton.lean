/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Scalar secant updates and the SR1 angle guard
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.QuasiNewtonUpdates

theorem identity_spd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    QuasiNewtonSPD (ContinuousLinearMap.id ℝ E) :=
  ⟨fun _ _ => rfl, fun _ hu => real_inner_self_pos.mpr hu⟩

theorem square_gradient (x : ℝ) : HasGradientAt (fun u : ℝ => u ^ 2) (2 * x) x := by
  apply HasDerivAt.hasGradientAt'
  refine ((hasDerivAt_id' x).fun_pow 2).congr_deriv ?_
  ring

/-- From `x = 1` along `-1`, a half step for `u²` recovers the exact Hessian.
The same displacement then solves the next model and is a descent direction. -/
theorem square_half_step_bfgs :
    let f := fun u : ℝ => u ^ 2
    let s := (1 / 2 : ℝ) • (-1 : ℝ)
    let y := gradient f (1 + s) - gradient f 1
    let I := ContinuousLinearMap.id ℝ ℝ
    let U := bfgs I s y
    StrongWolfe f 1 (-1) (1 / 4) (1 / 2) (1 / 2) ∧ 0 < ⟪s, y⟫ ∧
      U = (2 : ℝ) • I ∧ QuasiNewtonSPD U ∧ (∃! p, U p = -gradient f (1 + s)) ∧
      U s = -gradient f (1 + s) ∧ ⟪gradient f (1 + s), s⟫ < 0 := by
  intro f s y I U
  have hg (x : ℝ) : gradient f x = 2 * x := (square_gradient x).gradient
  have hdir : ⟪gradient f 1, -1⟫ < 0 := by norm_num [hg, Real.inner_apply]
  have hw : StrongWolfe f 1 (-1) (1 / 4) (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, (square_gradient _).differentiableAt,
      (square_gradient _).differentiableAt, ?_, ?_⟩
    · rw [Armijo, hg]
      norm_num [f, Real.inner_apply]
    · norm_num [hg, Real.inner_apply]
  obtain ⟨hsy, hsec, hspd, huniq, hdesc⟩ := bfgs_of_wolfe (identity_spd ℝ)
    hw.start.hasGradientAt hw.finish.hasGradientAt hw.pos hdir (by norm_num)
    (by norm_num) hw.wolfe.curvature
  have he : U s = y := hsec
  have hp : U s = -gradient f (1 + s) := by rw [he]; norm_num [y, hg, s]
  refine ⟨hw, hsy, ?_, hspd, huniq, hp, hdesc (by norm_num [hg]) s hp⟩
  apply ContinuousLinearMap.ext
  intro z
  unfold U y
  rw [bfgs_apply, hg, hg]
  norm_num [s, I, Real.inner_apply]
  ring

/-- Negative curvature replaces the positive scalar Hessian by its negative. -/
theorem bfgs_negative_curvature :
    let I := ContinuousLinearMap.id ℝ ℝ
    QuasiNewtonSPD I ∧ ⟪(1 : ℝ), -1⟫ < 0 ∧
      bfgs I 1 (-1) = -I ∧ ¬ QuasiNewtonSPD (bfgs I 1 (-1)) := by
  intro I
  have h : bfgs I 1 (-1) = -I := by
    apply ContinuousLinearMap.ext
    intro z
    norm_num [bfgs_apply, I, Real.inner_apply]
  refine ⟨identity_spd ℝ, by norm_num, h, fun hp => ?_⟩
  have ht := hp.pos 1 one_ne_zero
  rw [h] at ht
  norm_num [I, Real.inner_apply] at ht

/-- Inverse DFP maps a gradient difference of two to a unit displacement. -/
theorem inverseDFP_half :
    let H := ContinuousLinearMap.id ℝ ℝ
    let U := inverseDFP H 1 2
    U = (1 / 2 : ℝ) • H ∧ U 2 = 1 ∧ QuasiNewtonSPD U ∧ ⟪(1 : ℝ), -(U 1)⟫ < 0 := by
  intro H U
  obtain ⟨hsec, hspd, hdesc⟩ := inverseDFP_spec (s := 1) (y := 2) (identity_spd ℝ)
    (by norm_num [Real.inner_apply])
  refine ⟨?_, hsec, hspd, hdesc 1 one_ne_zero⟩
  apply ContinuousLinearMap.ext
  intro z
  norm_num [U, H, inverseDFP, bfgs_apply, Real.inner_apply]
  ring

/-- With zero gradient difference and nonzero displacement no linear inverse
secant model exists, regardless of its definiteness. -/
theorem zero_difference_no_inverse_secant {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {s : E} (hs : s ≠ 0) : ¬ ∃ H : E →L[ℝ] E, H 0 = s := by
  rintro ⟨H, h⟩
  exact hs (h.symm.trans (map_zero H))

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

/-- When the residual is orthogonal to the step the update is skipped, and the
unchanged identity fails the secant equation. -/
theorem sr1_orthogonal_skip (δ : ℝ) :
    let B := ContinuousLinearMap.id ℝ Plane
    let s := vec (1, 0)
    let y := vec (1, 1)
    ¬ SR1Guard (y - B s) s δ ∧ sr1 B s y δ = B ∧ sr1 B s y δ s ≠ y := by
  intro B s y
  have horth : ⟪y - B s, s⟫ = 0 := by
    norm_num [y, B, s, WithLp.prod_inner_apply, Real.inner_apply]
  have hskip : ¬ SR1Guard (y - B s) s δ := by
    intro h
    have hpos := (mul_pos (mul_pos h.pos (norm_pos_iff.mpr h.residual_ne))
      (norm_pos_iff.mpr h.step_ne)).trans_le h.angle
    simp [horth] at hpos
  refine ⟨hskip, sr1_skip hskip, ?_⟩
  rw [sr1_skip hskip]
  intro he
  exact zero_ne_one (congrArg WithLp.snd he)

/-- SR1 accepts this nonorthogonal residual. The correction meets the norm bound
and enforces the secant equation, but its second diagonal entry is negative. -/
theorem sr1_accepted_negative_diagonal :
    let B := ContinuousLinearMap.id ℝ Plane
    let s := vec (1, 0)
    let e₂ := vec (0, 1)
    let y := vec (1 / 2, 1)
    let v := y - B s
    let U := sr1 B s y (1 / 4)
    SR1Guard v s (1 / 4) ∧ (∀ u w, ⟪U u, w⟫ = ⟪u, U w⟫) ∧ U s = y ∧
      ‖U - B‖ ≤ ‖v‖ / (1 / 4 * ‖s‖) ∧ ⟪U e₂, e₂⟫ = -1 ∧ ¬ QuasiNewtonSPD U := by
  intro B s e₂ y v U
  have hguard : SR1Guard v s (1 / 4) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩
    · intro h
      have he := congrArg WithLp.snd h
      norm_num [v, y, B, s] at he
    · exact fun h => one_ne_zero (congrArg WithLp.fst h)
    · have hv : ‖v‖ ≤ 2 := by
        rw [WithLp.prod_norm_eq_of_L2, Real.sqrt_le_iff]
        norm_num [v, y, B, s]
      have hs : ‖s‖ = 1 := by norm_num [s, WithLp.prod_norm_eq_of_L2]
      have hden : ⟪v, s⟫ = -(1 / 2) := by
        norm_num [v, y, B, s, WithLp.prod_inner_apply, Real.inner_apply]
      rw [hden, hs]
      norm_num
      linarith
  obtain ⟨he, hsym, hsec, hnorm⟩ := sr1_guarded (B := B) (y := y) (fun _ _ => rfl) hguard
  have hdiag : ⟪U e₂, e₂⟫ = -1 := by
    unfold U
    rw [he]
    change ⟪e₂ + ⟪v, s⟫⁻¹ • (⟪v, e₂⟫ • v), e₂⟫ = -1
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    norm_num [e₂, v, y, B, s, WithLp.prod_inner_apply, Real.inner_apply]
  refine ⟨hguard, hsym, hsec, hnorm, hdiag, fun hp => ?_⟩
  have ht := hp.pos e₂ (fun h => one_ne_zero (congrArg WithLp.snd h))
  linarith only [ht, hdiag]

end Optimlib.Examples.QuasiNewtonUpdates

#print axioms Optimlib.QuasiNewtonSPD
#print axioms Optimlib.QuasiNewtonSPD.existsUnique_solve
#print axioms Optimlib.QuasiNewtonSPD.descent
#print axioms Optimlib.bfgs
#print axioms Optimlib.bfgs_apply
#print axioms Optimlib.bfgs_denom_pos
#print axioms Optimlib.bfgs_secant
#print axioms Optimlib.bfgs_spd
#print axioms Optimlib.bfgs_of_wolfe
#print axioms Optimlib.inverseDFP
#print axioms Optimlib.inverseDFP_spec
#print axioms Optimlib.SR1Guard
#print axioms Optimlib.sr1
#print axioms Optimlib.sr1_skip
#print axioms Optimlib.sr1_guarded
#print axioms Optimlib.Examples.QuasiNewtonUpdates.identity_spd
#print axioms Optimlib.Examples.QuasiNewtonUpdates.square_gradient
#print axioms Optimlib.Examples.QuasiNewtonUpdates.square_half_step_bfgs
#print axioms Optimlib.Examples.QuasiNewtonUpdates.bfgs_negative_curvature
#print axioms Optimlib.Examples.QuasiNewtonUpdates.inverseDFP_half
#print axioms Optimlib.Examples.QuasiNewtonUpdates.zero_difference_no_inverse_secant
#print axioms Optimlib.Examples.QuasiNewtonUpdates.sr1_orthogonal_skip
#print axioms Optimlib.Examples.QuasiNewtonUpdates.sr1_accepted_negative_diagonal
