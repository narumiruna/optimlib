import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.PrimalDualErgodic

local notation "D" => convexIndicator {(0 : ℝ)}
local notation "Z" => (fun _ : ℝ => (0 : EReal))
local notation "I" => ContinuousLinearMap.id ℝ ℝ
local notation "X" => Icc (0 : ℝ) 1
local notation "Y" => ({0} : Set ℝ)

private theorem conjugate : fenchelConjugate D = Z := by
  funext y
  simp [fenchelConjugate_convexIndicator, supportFunction]

private theorem data : IsPrimalDualProblem Z D (fun _ => 0) 0 := by
  refine ⟨isProperFunction_zero ℝ, convex_realEpigraph_zero ℝ, lowerSemicontinuous_const,
    by simp, convex_realEpigraph_convexIndicator (convex_singleton _), ?_,
    convexOn_const _ convex_univ, differentiable_const _, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_singleton.prod isClosed_Ici
  · exact (LipschitzWith.zero_iff _).mpr fun x y =>
      (gradient_const x 0).trans (gradient_const y 0).symm

private noncomputable def z : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | n + 1 =>
    let p := (z n).1 - 1 / 4 * (z n).2
    (p, (z n).2 + (2 * p - (z n).1))

private noncomputable def x (n : ℕ) : ℝ := (z n).1
private noncomputable def y (n : ℕ) : ℝ := (z n).2
private noncomputable def p := iterateAverage (fun i => x (i + 1)) 7
private noncomputable def q := iterateAverage (fun i => y (i + 1)) 7

theorem scalar_orbit : IsPrimalDualOrbit Z D (fun _ => 0) I (1 / 4) 1 x y := by
  intro i
  rw [isPrimalDualStep_zero_iff, conjugate, prox_zero (by norm_num), prox_zero zero_lt_one,
    ContinuousLinearMap.adjoint_id, one_smul]
  exact ⟨rfl, rfl⟩

theorem average_indices : p = 1 / 7 ∧ q = 337 / 448 ∧ z 7 = (-27 / 64, -27 / 64) := by
  norm_num [p, q, iterateAverage, Finset.sum_range_succ, x, y, z]

theorem average_bound :
    primalDualGapConstant I (1 / 4) 1 X Y (x 0) (y 0) = 5 / 2 ∧
      restrictedSaddleGap Z D (fun _ => 0) I X Y p q ≤ ↑((5 / 2 : ℝ) / 7) := by
  have he : primalDualGapConstant I (1 / 4) 1 X Y (x 0) (y 0) = 5 / 2 := by
    change primalDualGapConstant I (1 / 4) 1 X Y 1 0 = _
    rw [primalDualGapConstant, insert_eq_of_mem (show (1 : ℝ) ∈ X by norm_num),
      insert_eq_of_mem (show (0 : ℝ) ∈ Y from rfl), Real.diam_Icc zero_le_one]
    norm_num
  refine ⟨he, ?_⟩
  rw [← he]
  exact (primalDual_restrictedSaddleGap_le data (by norm_num) zero_lt_one (by norm_num)
    (nonempty_Icc.mpr zero_le_one) (singleton_nonempty _) (Metric.isBounded_Icc _ _)
    (isCompact_singleton.isBounded) (fun _ _ => EReal.zero_ne_top)
    (by rw [conjugate]; exact fun _ _ => EReal.zero_ne_top) (N := 7) (by norm_num)
    (fun i _ => scalar_orbit i)).2.2

theorem last_exceeds_bound :
    IsFenchelSaddle Z D (fun _ => 0) I 0 0 ∧
      ↑(primalDualGapConstant I (1 / 4) 1 X Y (x 0) (y 0) / 7) <
        restrictedSaddleGap Z D (fun _ => 0) I X Y (x 7) (y 7) := by
  refine ⟨by simp [IsFenchelSaddle, mem_effectiveDomain, saddleValue, conjugate], ?_⟩
  refine lt_of_lt_of_le ?_ (le_restrictedSaddleGap (show (1 : ℝ) ∈ X by norm_num)
    (show (0 : ℝ) ∈ Y from rfl))
  rw [average_bound.1, EReal.coe_lt_coe_iff]
  norm_num [saddleValue, conjugate, Real.inner_apply, x, y, average_indices.2.2]

theorem unrestricted_average_infinite :
    restrictedSaddleGap Z D (fun _ => 0) I (effectiveDomain Z)
      (effectiveDomain (fenchelConjugate D)) p q = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  refine lt_of_lt_of_le ?_ (le_restrictedSaddleGap (show (0 : ℝ) ∈ effectiveDomain Z from EReal.zero_ne_top)
    (show 7 * r + 1 ∈ effectiveDomain (fenchelConjugate D) by rw [conjugate]; exact EReal.zero_ne_top))
  rw [EReal.coe_lt_coe_iff, average_indices.1]
  norm_num [saddleValue, conjugate, Real.inner_apply]
  linarith

end Optimlib.Examples.PrimalDualErgodic

#print axioms Optimlib.primalDualGapConstant
#print axioms Optimlib.IsPrimalDualStep.saddle_le
#print axioms Optimlib.primalDual_average_le
#print axioms Optimlib.primalDual_restrictedSaddleGap_le
#print axioms Optimlib.Examples.PrimalDualErgodic.scalar_orbit
#print axioms Optimlib.Examples.PrimalDualErgodic.average_indices
#print axioms Optimlib.Examples.PrimalDualErgodic.average_bound
#print axioms Optimlib.Examples.PrimalDualErgodic.last_exceeds_bound
#print axioms Optimlib.Examples.PrimalDualErgodic.unrestricted_average_infinite
