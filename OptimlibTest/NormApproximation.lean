/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples

/-- A nonzero target and zero operator give positive cost but no unique control. -/
theorem zero_map_positive_residual :
    let A : ℝ →L[ℝ] ℝ := 0
    let T := socResidualEpigraph A 2 univ
    optimalValue (fun x => ‖A x - 2‖) univ = ↑(2 : ℝ) ∧
    optimalValue Prod.snd T = ↑(2 : ℝ) ∧
    (0, 2) ∈ minimizers Prod.snd T ∧ (1, 2) ∈ minimizers Prod.snd T ∧
    ¬ ∃! p, p ∈ minimizers Prod.snd T := by
  intro A T
  have hm (x : ℝ) : (x, 2) ∈ minimizers Prod.snd T := by
    rw [mem_minimizers_socResidualEpigraph_iff]
    norm_num [A, Real.norm_eq_abs, mem_minimizers_iff, isMinOn_iff]
  have hv : optimalValue Prod.snd T = ↑(2 : ℝ) := (mem_minimizers_iff_optimalValue.mp (hm 0)).2
  refine ⟨(optimalValue_socResidualEpigraph A 2 univ).symm.trans hv, hv, hm 0, hm 1, ?_⟩
  exact fun h => zero_ne_one (congrArg Prod.fst (h.unique (hm 0) (hm 1)))

/-- The control minimizes the residual, but a slack height is not optimal. -/
theorem residual_slack_height :
    let T := socResidualEpigraph (0 : ℝ →L[ℝ] ℝ) 2 univ
    (0, 3) ∈ T ∧ (0, 3) ∉ minimizers Prod.snd T := by
  intro T
  unfold T
  rw [mem_minimizers_socResidualEpigraph_iff, socResidualEpigraph_eq]
  norm_num [Real.norm_eq_abs]

theorem empty_residual_epigraph :
    let T := socResidualEpigraph (ContinuousLinearMap.id ℝ ℝ) 2 ∅
    T = ∅ ∧ optimalValue Prod.snd T = ⊤ ∧ minimizers Prod.snd T = ∅ := by
  intro T
  have he : T = ∅ := by simp [T, socResidualEpigraph_eq]
  refine ⟨he, ?_, ?_⟩
  · rw [optimalValue_socResidualEpigraph, optimalValue_empty]
  · simp [he, minimizers]

/-- Even an exact fit need not determine a unique preimage in a finite-rank problem. -/
theorem zero_residual_many_preimages :
    let A : ℝ →L[ℝ] ℝ := 0
    let f := fun x => ‖A x - 0‖
    optimalValue f univ = 0 ∧ minimizers f univ = univ := by
  intro A f
  refine ⟨(optimalValue_norm_residual_eq_zero_iff A 0).mpr A.toLinearMap.range.zero_mem, ?_⟩
  ext x
  simp [f, A, mem_minimizers_iff, isMinOn_iff]

private theorem nonpos_target_projects_to_zero {b : ℝ} (hb : b ≤ 0) :
    (0 : ℝ) ∈ minimizers (fun x => ‖x - b‖) (Ici 0) := by
  rw [mem_minimizers_norm_sub_iff b (convex_Ici _)]
  refine ⟨self_mem_Ici, fun w hw => ?_⟩
  rw [Real.inner_apply, sub_zero, zero_sub]
  exact mul_nonneg (neg_nonneg.mpr hb) hw

/-- At target `-2`, distance and half squared distance happen to agree. -/
theorem nonnegative_projection_neg_two :
    let T := socResidualEpigraph (ContinuousLinearMap.id ℝ ℝ) (-2) (Ici 0)
    (0, 2) ∈ minimizers Prod.snd T ∧
    optimalValue Prod.snd T = ↑(2 : ℝ) ∧
    optimalValue (halfSquaredDist (-2 : ℝ)) (Ici 0) = ↑(2 : ℝ) := by
  intro T
  have hm := nonpos_target_projects_to_zero (b := -2) (by norm_num)
  obtain ⟨hv, _, hh, _⟩ := optimalValues_of_mem_minimizers_norm_sub hm
  rw [mem_minimizers_socResidualEpigraph_iff, optimalValue_socResidualEpigraph]
  simp only [ContinuousLinearMap.id_apply, hm, hv, hh]
  norm_num [Real.norm_eq_abs]

/-- Target `-3` separates all three distance scales and the QP offset. -/
theorem nonnegative_projection_neg_three :
    let S := Ici (0 : ℝ)
    minimizers (fun x => ‖x - (-3)‖) S = {0} ∧
    optimalValue (fun x => ‖x - (-3)‖) S = ↑(3 : ℝ) ∧
    optimalValue (fun x => ‖x - (-3)‖ ^ 2) S = ↑(9 : ℝ) ∧
    optimalValue (halfSquaredDist (-3)) S = ↑(9 / 2 : ℝ) ∧
    optimalValue (quadraticObjective (.id ℝ ℝ) (-3)) S = 0 ∧
    optimalValue (fun x => ‖x - (-3)‖) S ≠ optimalValue (halfSquaredDist (-3)) S := by
  intro S
  have hm := nonpos_target_projects_to_zero (b := -3) (by norm_num)
  have hu := existsUnique_minimizer_norm_sub (-3 : ℝ) nonempty_Ici isClosed_Ici (convex_Ici 0)
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hx => hu.unique hx hm⟩, ?_⟩
  obtain ⟨hv, hs, hh, hq⟩ := optimalValues_of_mem_minimizers_norm_sub hm
  rw [show S = Ici 0 from rfl, hv, hs, hh, hq]
  norm_num [Real.norm_eq_abs]

/-- Positive regularization shrinks `2` to `1`; the two objective values differ. -/
theorem regularized_identity_two :
    let A := ContinuousLinearMap.id ℝ ℝ
    minimizers (regularizedLeastSquares A 2 1) univ = {1} ∧
    optimalValue (regularizedLeastSquares A 2 1) univ = ↑(2 : ℝ) ∧
    optimalValue (tikhonov A 2 1) univ = 1 := by
  intro A
  have hm : (1 : ℝ) ∈ minimizers (regularizedLeastSquares A 2 1) univ := by
    rw [mem_minimizers_regularizedLeastSquares_iff _ _ zero_le_one]
    norm_num [A]
  have ht := hm
  rw [minimizers_regularizedLeastSquares] at ht
  have hu := existsUnique_regularizedLeastSquares A 2 zero_lt_one
  refine ⟨eq_singleton_iff_unique_mem.mpr ⟨hm, fun _ hx => hu.unique hx hm⟩, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hm).2, (mem_minimizers_iff_optimalValue.mp ht).2,
    regularizedLeastSquares_eq_two_mul_tikhonov]
  norm_num [A, tikhonov, quadraticTracking, halfSquaredDist, Real.norm_eq_abs]

/-- Without a penalty, the zero operator leaves every control optimal. -/
theorem unregularized_zero_map :
    let f := regularizedLeastSquares (0 : ℝ →L[ℝ] ℝ) 2 0
    minimizers f univ = univ ∧ ¬ ∃! x, x ∈ minimizers f univ := by
  intro f
  rw [minimizers_regularizedLeastSquares]
  exact ⟨minimizers_tikhonov_zero _, not_existsUnique_tikhonov_zero _⟩

end Optimlib.Examples

#print axioms Optimlib.socResidualEpigraph
#print axioms Optimlib.socResidualEpigraph_eq
#print axioms Optimlib.optimalValue_socResidualEpigraph
#print axioms Optimlib.mem_minimizers_socResidualEpigraph_iff
#print axioms Optimlib.minimizers_norm_residual_nonempty
#print axioms Optimlib.optimalValue_norm_residual_eq_zero_iff
#print axioms Optimlib.minimizers_sq_norm_sub
#print axioms Optimlib.minimizers_norm_sub_eq_halfSquaredDist
#print axioms Optimlib.minimizers_norm_sub_eq_quadraticObjective
#print axioms Optimlib.mem_minimizers_norm_sub_iff
#print axioms Optimlib.existsUnique_minimizer_norm_sub
#print axioms Optimlib.optimalValues_of_mem_minimizers_norm_sub
#print axioms Optimlib.regularizedLeastSquares
#print axioms Optimlib.regularizedLeastSquares_eq_two_mul_tikhonov
#print axioms Optimlib.minimizers_regularizedLeastSquares
#print axioms Optimlib.mem_minimizers_regularizedLeastSquares_iff
#print axioms Optimlib.existsUnique_regularizedLeastSquares
#print axioms Optimlib.isUnit_regularizedNormalMatrix
#print axioms Optimlib.minimizers_regularizedLeastSquares_matrix
#print axioms Optimlib.Examples.zero_map_positive_residual
#print axioms Optimlib.Examples.residual_slack_height
#print axioms Optimlib.Examples.empty_residual_epigraph
#print axioms Optimlib.Examples.zero_residual_many_preimages
#print axioms Optimlib.Examples.nonnegative_projection_neg_two
#print axioms Optimlib.Examples.nonnegative_projection_neg_three
#print axioms Optimlib.Examples.regularized_identity_two
#print axioms Optimlib.Examples.unregularized_zero_map
