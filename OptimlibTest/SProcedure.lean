/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Matrix Optimlib.QuadraticPolynomial

namespace Optimlib.Examples.SProcedure

/-- On the interval `x² ≤ 1`, the target `1 - x²` is the negative of the constraint. -/
noncomputable def intervalTarget : QuadraticPolynomial Unit :=
  ⟨-1, 0, 1, isSymm_one.neg⟩

private theorem interval_eval (x : Unit → ℝ) :
    intervalTarget.eval x = 1 - x () ^ 2 ∧ (unitBall Unit).eval x = x () ^ 2 - 1 := by
  simp [eval, intervalTarget, unitBall, neg_mulVec, dotProduct, sq, sub_eq_add_neg]
  exact add_comm _ _

/-- The multiplier `1` gives the zero polynomial and hence a PSD matrix. -/
theorem interval_certificate :
    (intervalTarget.matrix + (1 : ℝ) • (unitBall Unit).matrix).PosSemidef := by
  rw [posSemidef_add_smul_iff]
  intro x
  rw [(interval_eval x).1, (interval_eval x).2]
  linarith

theorem interval_nonneg (x : ℝ) (hx : x ^ 2 - 1 ≤ 0) : 0 ≤ 1 - x ^ 2 := by
  let y : Unit → ℝ := fun _ => x
  rw [← (interval_eval y).1]
  apply nonneg_of_posSemidef_add_smul _ _ zero_le_one interval_certificate
  rwa [(interval_eval y).2]

/-- Subtracting the multiplier instead of adding it fails for every `μ ≥ 0`.
The test point `2` is outside the feasible interval. -/
theorem interval_wrong_sign (μ : ℝ) (hμ : 0 ≤ μ) :
    ¬ (intervalTarget.matrix - μ • (unitBall Unit).matrix).PosSemidef := by
  rw [sub_eq_add_neg, ← neg_smul, posSemidef_add_smul_iff]
  intro h
  let y : Unit → ℝ := fun _ => 2
  specialize h y
  rw [(interval_eval y).1, (interval_eval y).2] at h
  norm_num [y] at h
  linarith

/-- A nonconvex target with a linear term: `2 + 2x₁ - x₂²`. -/
noncomputable def diskTarget : QuadraticPolynomial (Fin 2) :=
  ⟨!![0, 0; 0, -1], ![1, 0], 2, IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

/-- On adding the disk constraint, only the square `(x₁ + 1)²` remains. -/
theorem disk_certificate :
    (diskTarget.matrix + (1 : ℝ) • (unitBall (Fin 2)).matrix).PosSemidef := by
  rw [posSemidef_add_smul_iff]
  intro x
  simp [diskTarget, unitBall, eval, dotProduct, mulVec, Fin.sum_univ_two]
  nlinarith [sq_nonneg (x 0 + 1)]

theorem disk_nonneg : ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ≤ 1 → 0 ≤ diskTarget.eval x.ofLp :=
  diskTarget.nonneg_unitBall_iff_posSemidef.mpr ⟨1, zero_le_one, disk_certificate⟩

theorem disk_exists_multiplier :
    ∃ μ : ℝ, 0 ≤ μ ∧ (diskTarget.matrix + μ • (unitBall (Fin 2)).matrix).PosSemidef :=
  diskTarget.nonneg_unitBall_iff_posSemidef.mp disk_nonneg

/-- Without a strict point, the implication for `g = x²`, `q = x` still holds. -/
theorem flat_implication : (∀ x : ℝ, x ^ 2 ≤ 0 → 0 ≤ x) ∧ ¬ ∃ x : ℝ, x ^ 2 < 0 := by
  exact ⟨fun x hx => ((sq_nonpos_iff x).mp hx).ge, fun ⟨x, hx⟩ => (sq_nonneg x).not_gt hx⟩

/-- No real multiplier works, even if its sign is unrestricted. -/
theorem flat_no_multiplier : ¬ ∃ μ : ℝ, ∀ x : ℝ, 0 ≤ x + μ * x ^ 2 := by
  rintro ⟨μ, h⟩
  specialize h (-1 / (|μ| + 1))
  have hp : 0 < |μ| + 1 := by positivity
  field_simp at h
  linarith [le_abs_self μ]

/-- The same obstruction expressed in the polynomial and matrix API. -/
theorem flat_no_certificate :
    let q : QuadraticPolynomial Unit := ⟨0, fun _ => 1 / 2, 0, isSymm_zero⟩
    let g : QuadraticPolynomial Unit := ⟨1, 0, 0, isSymm_one⟩
    (∀ x, g.eval x ≤ 0 → 0 ≤ q.eval x) ∧
      ¬ ∃ μ : ℝ, 0 ≤ μ ∧ (q.matrix + μ • g.matrix).PosSemidef := by
  intro q g
  have hq (x : Unit → ℝ) : q.eval x = x () := by simp [q, eval, dotProduct]
  have hg (x : Unit → ℝ) : g.eval x = x () ^ 2 := by simp [g, eval, dotProduct, sq]
  simp only [posSemidef_add_smul_iff, hq, hg]
  refine ⟨fun x => flat_implication.1 (x ()), ?_⟩
  rintro ⟨μ, _, hμ⟩
  exact flat_no_multiplier ⟨μ, fun x => hμ (fun _ => x)⟩

/-- Minimize `x₁² + 3` subject to `1 - 2x₁x₂ ≤ 0`. -/
noncomputable def hyperbolaObjective : QuadraticPolynomial (Fin 2) :=
  ⟨!![1, 0; 0, 0], 0, 3, IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

noncomputable def hyperbolaConstraint : QuadraticPolynomial (Fin 2) :=
  ⟨!![0, -1; -1, 0], 0, 1, IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl⟩

private theorem hyperbola_eval (x : Fin 2 → ℝ) :
    hyperbolaObjective.eval x = x 0 ^ 2 + 3 ∧
    hyperbolaConstraint.eval x = 1 - 2 * x 0 * x 1 := by
  simp [hyperbolaObjective, hyperbolaConstraint, eval, dotProduct, mulVec, Fin.sum_univ_two, sq]
  ring

private theorem hyperbola_strict : ∃ x, hyperbolaConstraint.eval x < 0 := by
  refine ⟨![1, 1], ?_⟩
  rw [(hyperbola_eval _).2]
  norm_num

/-- The bound `3` has a matrix certificate. Points `(t, 1/t)` approach it. -/
theorem hyperbola_value :
    optimalValue hyperbolaObjective.eval {x | hyperbolaConstraint.eval x ≤ 0} = (3 : ℝ) := by
  apply le_antisymm
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro r hr
    have h : 0 < r - 3 := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr)
    let t := Real.sqrt (r - 3)
    have ht : 0 < t := Real.sqrt_pos.mpr h
    let x := ![t, t⁻¹]
    have hx : hyperbolaConstraint.eval x ≤ 0 := by
      rw [(hyperbola_eval x).2]
      change 1 - 2 * t * t⁻¹ ≤ 0
      rw [mul_assoc, mul_inv_cancel₀ ht.ne']
      norm_num
    apply (optimalValue_le hyperbolaObjective.eval (show x ∈ {y | hyperbolaConstraint.eval y ≤ 0}
      from hx)).trans
    rw [EReal.coe_le_coe_iff, (hyperbola_eval x).1]
    change t ^ 2 + 3 ≤ r
    rw [Real.sq_sqrt h.le]
    linarith
  · apply (hyperbolaObjective.lowerBound_iff hyperbolaConstraint hyperbola_strict 3).mpr
    refine ⟨0, le_rfl, ?_⟩
    rw [zero_smul, add_zero, ← nonneg_iff_posSemidef]
    intro x
    rw [eval_subConst, (hyperbola_eval x).1, add_sub_cancel_right]
    exact sq_nonneg _

/-- The multiplier attains the dual value, but the primal infimum is not attained. -/
theorem hyperbola_dual_only :
    (∃ μ : ℝ, 0 ≤ μ ∧ lagrangeDualFunction hyperbolaObjective.eval hyperbolaConstraint.eval μ =
      (3 : ℝ) ∧ lagrangeDualValue (ProperCone.nonneg ℝ ℝ) hyperbolaObjective.eval
        hyperbolaConstraint.eval = (3 : ℝ)) ∧
    minimizers hyperbolaObjective.eval {x | hyperbolaConstraint.eval x ≤ 0} = ∅ := by
  refine ⟨hyperbolaObjective.strongDuality hyperbolaConstraint hyperbola_strict hyperbola_value,
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_⟩
  obtain ⟨hf, he⟩ := mem_minimizers_iff_optimalValue.mp hx
  rw [hyperbola_value, EReal.coe_eq_coe_iff, (hyperbola_eval x).1] at he
  have hz : x 0 = 0 := (sq_nonpos_iff _).mp (by linarith)
  change hyperbolaConstraint.eval x ≤ 0 at hf
  rw [(hyperbola_eval x).2, hz] at hf
  norm_num at hf

end Optimlib.Examples.SProcedure

#print axioms Optimlib.quadraticJointRange
#print axioms Optimlib.zero_mem_quadraticJointRange
#print axioms Optimlib.smul_mem_quadraticJointRange
#print axioms Optimlib.add_mem_quadraticJointRange
#print axioms Optimlib.convex_quadraticJointRange
#print axioms Optimlib.exists_quadraticForm_multiplier
#print axioms Optimlib.QuadraticPolynomial
#print axioms Optimlib.QuadraticPolynomial.matrix
#print axioms Optimlib.QuadraticPolynomial.eval
#print axioms Optimlib.QuadraticPolynomial.matrix_apply_one
#print axioms Optimlib.QuadraticPolynomial.nonneg_iff_posSemidef
#print axioms Optimlib.QuadraticPolynomial.posSemidef_add_smul_iff
#print axioms Optimlib.QuadraticPolynomial.nonneg_of_posSemidef_add_smul
#print axioms Optimlib.QuadraticPolynomial.sProcedure
#print axioms Optimlib.QuadraticPolynomial.subConst
#print axioms Optimlib.QuadraticPolynomial.eval_subConst
#print axioms Optimlib.QuadraticPolynomial.lowerBound_iff
#print axioms Optimlib.QuadraticPolynomial.strongDuality
#print axioms Optimlib.QuadraticPolynomial.unitBall
#print axioms Optimlib.QuadraticPolynomial.eval_unitBall
#print axioms Optimlib.QuadraticPolynomial.nonneg_unitBall_iff_posSemidef
#print axioms Optimlib.Examples.SProcedure.intervalTarget
#print axioms Optimlib.Examples.SProcedure.interval_certificate
#print axioms Optimlib.Examples.SProcedure.interval_nonneg
#print axioms Optimlib.Examples.SProcedure.interval_wrong_sign
#print axioms Optimlib.Examples.SProcedure.diskTarget
#print axioms Optimlib.Examples.SProcedure.disk_certificate
#print axioms Optimlib.Examples.SProcedure.disk_nonneg
#print axioms Optimlib.Examples.SProcedure.disk_exists_multiplier
#print axioms Optimlib.Examples.SProcedure.flat_implication
#print axioms Optimlib.Examples.SProcedure.flat_no_multiplier
#print axioms Optimlib.Examples.SProcedure.flat_no_certificate
#print axioms Optimlib.Examples.SProcedure.hyperbolaObjective
#print axioms Optimlib.Examples.SProcedure.hyperbolaConstraint
#print axioms Optimlib.Examples.SProcedure.hyperbola_value
#print axioms Optimlib.Examples.SProcedure.hyperbola_dual_only
