/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Exact termination and breakdown of linear conjugate gradients -/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.LinearCG

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

private noncomputable def diag (c : ℝ) : Plane →L[ℝ] Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
    ((WithLp.fstL 2 ℝ ℝ ℝ).prod (c • WithLp.sndL 2 ℝ ℝ ℝ))

private theorem diag_apply (c : ℝ) (x : Plane) : diag c x = vec (x.fst, c * x.snd) := rfl

private theorem diag_symmetric (c : ℝ) (x y : Plane) : ⟪diag c x, y⟫ = ⟪x, diag c y⟫ := by
  simp [diag_apply, WithLp.prod_inner_apply]
  ring

private theorem diag_three_pos (x : Plane) (hx : x ≠ 0) : 0 < ⟪diag 3 x, x⟫ := by
  have h := real_inner_self_pos.mpr hx
  rw [WithLp.prod_inner_apply] at h
  simp [diag_apply, WithLp.prod_inner_apply] at h ⊢
  nlinarith [sq_nonneg x.snd]

local notation "rhs" => vec (1, 1)
local notation "z" => linearCG (diag 3) rhs 0

/-- The dimension bound is sharp: the first residual is nonzero, but after
exactly two steps we have the unique solution and the state freezes. -/
theorem two_steps_not_one :
    (z 0).r ≠ 0 ∧ (z 1).r = vec (1 / 2, -1 / 2) ∧ diag 3 (z 1).x ≠ rhs ∧
    (z 2).x = vec (1, 1 / 3) ∧ diag 3 (z 2).x = rhs ∧ ∀ n ≥ 2, z n = z 2 := by
  have hr : (z 0).r ≠ 0 := by
    rw [cg_zero]
    simp only [map_zero, sub_zero]
    exact fun h => one_ne_zero (congrArg WithLp.fst h)
  have hr₁ : (z 1).r = vec (1 / 2, -1 / 2) := by
    rw [(cg_step diag_three_pos hr).2.2.1, cg_zero]
    apply WithLp.ofLp_injective 2
    norm_num [diag_apply, WithLp.prod_inner_apply, WithLp.prod_norm_sq_eq_of_L2]
  have hdim : Module.finrank ℝ Plane = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have h₂ := cg_terminates rhs 0 (diag_symmetric 3) diag_three_pos
  rw [hdim] at h₂
  have hsol : diag 3 (vec (1, 1 / 3)) = rhs := by norm_num [diag_apply]
  have hr₂ : (z 2).r = 0 := by rw [cg_residual, h₂.1, sub_self]
  refine ⟨hr, hr₁, ?_, (h₂.2.1 _ hsol).symm, h₂.1, fun _ => cg_freeze _ _ _ hr₂⟩
  intro h
  rw [cg_residual, h, sub_self] at hr₁
  have he := congrArg WithLp.fst hr₁
  norm_num at he

/-- The second search direction is conjugate to the first, whereas the two
residuals are orthogonal in the original inner product. -/
theorem two_orthogonalities :
    ⟪(z 1).r, (z 0).r⟫ = 0 ∧ ⟪(z 1).d, diag 3 (z 0).d⟫ = 0 ∧
      ⟪(z 1).d, (z 0).d⟫ ≠ 0 := by
  obtain ⟨_, hrr, hdd⟩ := cg_orthogonality rhs 0 (diag_symmetric 3) diag_three_pos 1
  refine ⟨hrr 0 (by decide), hdd 0 (by decide), ?_⟩
  rw [(cg_step diag_three_pos two_steps_not_one.1).2.2.2, inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, two_steps_not_one.2.1, cg_zero]
  norm_num [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_inner_apply]

/-- With a solved start no positive step is needed, even at index zero. -/
theorem solved_start {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (x : E) (n : ℕ) : linearCG A (A x) x n = ⟨x, 0, 0⟩ := by
  have hr : (linearCG A (A x) x 0).r = 0 := sub_self _
  rw [cg_freeze _ _ _ hr (Nat.zero_le n), cg_zero, sub_self]

/-- Symmetry and solvability do not suffice. For `diag(1,-1)` the very first
step equation has a zero denominator and a strictly positive numerator. -/
theorem indefinite_zero_denominator :
    let A := diag (-1)
    let s := linearCG A rhs 0 0
    (∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫) ∧ A (vec (1, -1)) = rhs ∧
      0 < ‖s.r‖ ^ 2 ∧ ⟪s.d, A s.d⟫ = 0 ∧
      (¬ ∃ α : ℝ, α * ⟪s.d, A s.d⟫ = ‖s.r‖ ^ 2) ∧ cgStep A s = s := by
  intro A s
  have hr : 0 < ‖s.r‖ ^ 2 := by
    norm_num [s, cg_zero, WithLp.prod_norm_sq_eq_of_L2]
  have hd : ⟪s.d, A s.d⟫ = 0 := by
    norm_num [s, A, cg_zero, diag_apply, WithLp.prod_inner_apply]
  refine ⟨diag_symmetric _, by norm_num [A, diag_apply], hr, hd, ?_, ?_⟩
  · rintro ⟨α, h⟩
    rw [hd, mul_zero] at h
    exact hr.ne h
  · rw [cgStep, ite_eq_right (fun h => h.2.ne' hd)]

end Optimlib.Examples.LinearCG

#print axioms Optimlib.CGState
#print axioms Optimlib.cgStep
#print axioms Optimlib.linearCG
#print axioms Optimlib.cg_zero
#print axioms Optimlib.cg_succ
#print axioms Optimlib.cg_residual
#print axioms Optimlib.cg_direction_eq_zero
#print axioms Optimlib.cg_freeze
#print axioms Optimlib.cg_residual_pairing
#print axioms Optimlib.cg_denom_pos
#print axioms Optimlib.cg_step
#print axioms Optimlib.cg_orthogonality
#print axioms Optimlib.cg_exact_line_search
#print axioms Optimlib.cg_terminates
#print axioms Optimlib.Examples.LinearCG.diag
#print axioms Optimlib.Examples.LinearCG.diag_apply
#print axioms Optimlib.Examples.LinearCG.diag_symmetric
#print axioms Optimlib.Examples.LinearCG.diag_three_pos
#print axioms Optimlib.Examples.LinearCG.two_steps_not_one
#print axioms Optimlib.Examples.LinearCG.two_orthogonalities
#print axioms Optimlib.Examples.LinearCG.solved_start
#print axioms Optimlib.Examples.LinearCG.indefinite_zero_denominator
