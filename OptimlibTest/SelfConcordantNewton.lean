/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

private noncomputable def logPlus (x : ℝ) := -Real.log x + x

private theorem logPlus_hessian : HasLocalHessian (Ioi 0) logPlus negLogHessian := by
  unfold logPlus
  simpa [add_comm] using hasLocalHessian_negLog.add_linear 1

private theorem logPlus_gradient {x : ℝ} (hx : 0 < x) : gradient logPlus x = -x⁻¹ + 1 :=
  ((Real.hasDerivAt_log hx.ne').fun_neg.fun_add (hasDerivAt_id' x)).hasGradientAt'.gradient

private theorem logPlus_direction {x d : ℝ} (hx : 0 < x) (hd : d = x * (1 - x)) :
    EqualityNewtonDirection (0 : ℝ →L[ℝ] ℝ) (negLogHessian x) (gradient logPlus x) d 0 := by
  refine ⟨?_, rfl⟩
  simp [hd, logPlus_gradient hx, negLogHessian]
  field_simp
  ring

/-- At the unique positive root of the gradient, the full step has zero decrement. -/
theorem logPlus_root :
    (∀ x : ℝ, 0 < x → (gradient logPlus x = 0 ↔ x = 1)) ∧
      EqualityNewtonDirection (0 : ℝ →L[ℝ] ℝ) (negLogHessian 1) (gradient logPlus 1) 0 0 ∧
      localNorm (negLogHessian 1) 0 = 0 ∧
      1 + (0 : ℝ) ∈ Ioi (0 : ℝ) ∧ localNorm (negLogHessian (1 + 0)) 0 ≤ 0 := by
  have hd := logPlus_direction (x := 1) (d := 0) one_pos (by norm_num)
  refine ⟨?_, hd, localNorm_zero _, ?_⟩
  · intro x hx
    rw [logPlus_gradient hx, neg_add_eq_zero, inv_eq_one]
  · have he := hd
    rw [← add_zero (1 : ℝ)] at he
    simpa only [localNorm_zero, zero_div, zero_pow (by decide : 2 ≠ 0)] using
      logPlus_hessian.full_step mixedSelfConcordantOn_negLog hessianPosOn_negLog
        dikinOn_negLog (mem_Ioi.mpr one_pos) hd (by simp) he

/-- At the closed quarter endpoint, a full step goes from `5/4` to `15/16`.
The new decrement is exactly `1/16`, within the predicted `1/9`. -/
theorem logPlus_full_step :
    let x : ℝ := 5 / 4
    let d : ℝ := -5 / 16
    let e : ℝ := 15 / 256
    localNorm (negLogHessian x) d = 1 / 4 ∧ x + d = 15 / 16 ∧ x + d ∈ Ioi 0 ∧
      localNorm (negLogHessian (x + d)) e = 1 / 16 ∧
      localNorm (negLogHessian (x + d)) e ≤ 1 / 9 := by
  intro x d e
  have hx : 0 < x := by norm_num [x]
  have hy : 0 < x + d := by norm_num [x, d]
  have hd := logPlus_direction hx (d := d) (by norm_num [x, d])
  have he := logPlus_direction hy (d := e) (by norm_num [x, d, e])
  have hr : localNorm (negLogHessian x) d = 1 / 4 := by
    norm_num [localNorm_negLogHessian hx, x, d]
  obtain ⟨hmem, hle⟩ := logPlus_hessian.full_step mixedSelfConcordantOn_negLog
    hessianPosOn_negLog dikinOn_negLog hx hd (by rw [hr]; norm_num) he
  refine ⟨hr, by norm_num [x, d], hmem, ?_, hle.trans_eq ?_⟩
  · rw [localNorm_negLogHessian hy]
    norm_num [x, d, e]
  · rw [hr]
    norm_num

/-- From `3`, the full step leaves the domain. The damped step reaches the root
and attains the logarithmic decrease bound. -/
theorem logPlus_damping :
    let d : ℝ := -6
    let r := localNorm (negLogHessian 3) d
    let y := 3 + (1 / (1 + r)) • d
    r = 2 ∧ 3 + d ∉ Ioi 0 ∧ y = 1 ∧ y ∈ Ioi 0 ∧
      logPlus y ≤ logPlus 3 - (r - Real.log (1 + r)) ∧
      logPlus 3 - logPlus y = 2 - Real.log 3 := by
  intro d r y
  have hx : (0 : ℝ) < 3 := by norm_num
  have hd := logPlus_direction hx (d := d) (by norm_num [d])
  have hr : r = 2 := by unfold r; rw [localNorm_negLogHessian hx]; norm_num [d]
  have hy : y = 1 := by unfold y; rw [hr]; norm_num [d]
  obtain ⟨hmem, _, hdec⟩ := logPlus_hessian.damped_step mixedSelfConcordantOn_negLog
    hessianPosOn_negLog dikinOn_negLog hx hd
  refine ⟨hr, by norm_num [d], hy, hmem, hdec, ?_⟩
  rw [hy]
  simp [logPlus]
  ring

/-- The damped prefix `3/4, 9/10, 54/55` crosses the `1/16` threshold
on its second step. The lower bound `1` follows from `log x ≤ x - 1`. -/
theorem logPlus_two_damped_steps :
    let η : ℝ := 1 / 16
    (2 : ℝ) ≤ (logPlus (3 / 4) - 1) / (η - Real.log (1 + η)) ∧
      localNorm (negLogHessian (54 / 55)) (54 / 55 * (1 - 54 / 55)) ≤ η := by
  intro η
  let x (i : ℕ) : ℝ := if i = 0 then 3 / 4 else if i = 1 then 9 / 10 else 54 / 55
  have hl (y : ℝ) (hy : y ∈ Ioi (0 : ℝ)) : 1 ≤ logPlus y := by
    unfold logPlus
    linarith only [Real.log_le_sub_one_of_pos hy]
  constructor
  · have h := logPlus_hessian.damped_steps_le mixedSelfConcordantOn_negLog hessianPosOn_negLog
      dikinOn_negLog (A := (0 : ℝ →L[ℝ] ℝ)) (x := x) (by norm_num [x])
      (fun y hy _ => hl y hy) (η := η) (by norm_num [η]) (n := 2)
    suffices h' : (↑(2 : ℕ) : ℝ) ≤ (logPlus (x 0) - 1) / (η - Real.log (1 + η)) by
      simpa [x] using h'
    apply h
    intro i hi
    have hx : 0 < x i := by unfold x; split_ifs <;> norm_num
    refine ⟨_, _, logPlus_direction hx rfl, ?_⟩
    rw [localNorm_negLogHessian hx]
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> norm_num [x, η]
  · rw [localNorm_negLogHessian (by norm_num : (0 : ℝ) < 54 / 55)]
    norm_num [η]

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

/-- On `x₂ = 1`, the normal gradient component is nonzero. Only the tangential
component counts toward the quarter threshold. -/
theorem quarter_on_affine_slice :
    let A := WithLp.sndL 2 ℝ ℝ ℝ
    let I := ContinuousLinearMap.id ℝ Plane
    let f (z : Plane) := ‖z‖ ^ 2 / 2
    let x := vec (1 / 4, 1)
    let d := vec (-1 / 4, 0)
    A x = 1 ∧ d ≠ 0 ∧ EqualityNewtonDirection A I (gradient f x) d (-1) ∧
      localNorm I d = 1 / 4 ∧ A (x + d) = 1 ∧
      (∀ z, A z = 0 → |⟪gradient f x, z⟫| ≤ 1 / 4 * localNorm I z) ∧
      ∃ p : Plane × ℝ, EqualityNewtonDirection A I (gradient f (x + d)) p.1 p.2 ∧
        localNorm I p.1 ≤ 1 / 9 := by
  intro A I f x d
  have hd : EqualityNewtonDirection A I (gradient f x) d (-1) := by
    refine ⟨?_, rfl⟩
    unfold f
    rw [gradient_halfNormSq]
    apply ext_inner_right ℝ
    intro z
    rw [inner_add_left, A.adjoint_inner_left, inner_neg_left]
    simp [I, A, x, d, WithLp.prod_inner_apply]
    ring
  have hr : localNorm I d = 1 / 4 := by
    rw [localNorm_id, WithLp.prod_norm_eq_of_L2]
    change Real.sqrt (‖(-1 / 4 : ℝ)‖ ^ 2 + ‖(0 : ℝ)‖ ^ 2) = _
    rw [norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero, Real.sqrt_sq (norm_nonneg _)]
    norm_num
  have hf := hasLocalHessian_normSq (E := Plane)
  have hD : DikinOn univ (fun _ => I) := fun _ _ _ _ => mem_univ _
  have hA : Function.Surjective A := fun t => ⟨vec (0, t), rfl⟩
  refine ⟨rfl, ?_, hd, hr, ?_, (hf.decrement_le_iff (mem_univ x) hd (by norm_num)).mp hr.le,
    (hf.exists_next_of_quarter (mixedSelfConcordantOn_const univ I) (hessianPosOn_id univ)
      hD hA (mem_univ x) hd hr.le).2⟩
  · intro he
    rw [he, localNorm_zero] at hr
    norm_num at hr
  · rw [map_add, hd.tangent, add_zero]
    rfl

#print axioms HasLocalHessian.decrement_le_iff
#print axioms HasLocalHessian.full_step
#print axioms HasLocalHessian.exists_next_of_quarter
#print axioms HasLocalHessian.damped_step
#print axioms HasLocalHessian.damped_steps_le
#print axioms logPlus_root
#print axioms logPlus_full_step
#print axioms logPlus_damping
#print axioms logPlus_two_damped_steps
#print axioms quarter_on_affine_slice

end Optimlib.Examples
