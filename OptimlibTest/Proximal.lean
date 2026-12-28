/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- Even the unbounded linear objective has a unique proximal point. Its proximal map
is a translation, so the firm nonexpansiveness bound is sharp. -/
theorem prox_linear_translation {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    let f := fun z : ℝ => (z : EReal)
    (∃! p, IsMinOn (proxObjective f t x) Set.univ p) ∧ prox f t x = x - t ∧
    ‖prox f t x - prox f t y‖ ^ 2 = ⟪x - y, prox f t x - prox f t y⟫ := by
  intro f
  have hf : IsProperFunction f := ⟨EReal.coe_ne_bot, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph f) := by
    simpa only [realEpigraph, f, Set.mem_univ, true_and, id_eq, EReal.coe_le_coe_iff]
      using (convexOn_id (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  have hl : LowerSemicontinuous f := continuous_coe_real_ereal.lowerSemicontinuous
  have he (z : ℝ) : prox f t z = z - t := by
    apply (prox_eq_iff hf hc hl ht z _).mpr
    refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun w => ?_⟩
    unfold f
    rw [sub_sub_cancel, smul_eq_mul, inv_mul_cancel₀ ht.ne', Real.inner_apply,
      one_mul, ← EReal.coe_add, add_sub_cancel]
  refine ⟨existsUnique_prox hf hc hl ht x, he x,
    le_antisymm (prox_norm_sub_sq_le_inner hf hc hl ht x y) ?_⟩
  rw [he, he, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]

/-- On a closed convex cone the proximal map of its indicator is the A02 projection. -/
theorem prox_indicator_cone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (K : ProperCone ℝ H) {t : ℝ} (ht : 0 < t) (x : H) :
    prox (convexIndicator (K : Set H)) t x = coneProjection K x := by
  rw [prox_convexIndicator_eq_iff K.nonempty K.isClosed K.convex ht,
    mem_minimizers_iff_coneProjection]

/-- Both threshold endpoints map to zero, and the outer branches have opposite shifts. -/
theorem prox_abs_thresholds :
    let f := fun z : ℝ => (↑|z| : EReal)
    prox f 2 (-5) = -3 ∧ prox f 2 (-2) = 0 ∧ prox f 2 1 = 0 ∧
    prox f 2 2 = 0 ∧ prox f 2 5 = 3 := by
  norm_num [prox_abs (by norm_num : (0 : ℝ) < 2), softThreshold]

/-- In Lean `0⁻¹ = 0`. For a zero objective the formal residual condition at step
zero holds everywhere, so it cannot characterize a single proximal point. -/
theorem prox_zero_step_fails :
    let f := fun _ : ℝ => (0 : EReal)
    (¬ ∃! p, IsMinOn (proxObjective f 0 1) Set.univ p) ∧
    ¬ ∀ p, prox f 0 1 = p ↔ (0 : ℝ)⁻¹ • (1 - p) ∈ convexSubdiff f p := by
  intro f
  constructor
  · intro h
    have hm (p : ℝ) : IsMinOn (proxObjective f 0 1) Set.univ p := by
      simp [isMinOn_univ_iff, proxObjective, f]
    exact zero_ne_one (h.unique (hm 0) (hm 1))
  · intro h
    have he (p : ℝ) := (h p).mpr (by simp [f, mem_convexSubdiff])
    exact zero_ne_one ((he 0).symm.trans (he 1))

end Optimlib.Examples

#print axioms Optimlib.proxObjective
#print axioms Optimlib.prox
#print axioms Optimlib.isMinOn_proxObjective_iff
#print axioms Optimlib.existsUnique_prox
#print axioms Optimlib.prox_eq_iff_isMinOn
#print axioms Optimlib.prox_eq_iff
#print axioms Optimlib.prox_mem_convexSubdiff
#print axioms Optimlib.prox_norm_sub_sq_le_inner
#print axioms Optimlib.isMinOn_proxObjective_convexIndicator_iff
#print axioms Optimlib.prox_convexIndicator_eq_iff
#print axioms Optimlib.softThreshold
#print axioms Optimlib.prox_abs
#print axioms Optimlib.Examples.prox_linear_translation
#print axioms Optimlib.Examples.prox_indicator_cone
#print axioms Optimlib.Examples.prox_abs_thresholds
#print axioms Optimlib.Examples.prox_zero_step_fails
