/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- On the positive-scale slice the rotated cone is exactly the perspective epigraph. -/
theorem perspective_norm_sq_epigraph_iff_soc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    ((x, t) ∈ perspectiveDomain Set.univ ∧ perspective (fun y : E => ‖y‖ ^ 2) (x, t) ≤ r) ↔
      WithLp.toLp 2 (r + t, WithLp.toLp 2 (r - t, (2 : ℝ) • x)) ∈
        secondOrderCone (WithLp 2 (ℝ × E)) := by
  rw [perspective_norm_sq x ht, ← rotated_norm_sq_iff_mem_secondOrderCone]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨(div_nonneg (sq_nonneg _) ht.le).trans h, ht.le, (div_le_iff₀ ht).mp h⟩
  · rintro ⟨_, _, h⟩
    exact ⟨⟨ht, Set.mem_univ _⟩, (div_le_iff₀ ht).mpr h⟩

local notation "K" => secondOrderCone (WithLp 2 (ℝ × ℝ))

/-- At `(3, 2)` the epigraph includes height `9/2` but not height `4`. -/
theorem perspective_soc_threshold :
    WithLp.toLp 2 (9 / 2 + 2, WithLp.toLp 2 (9 / 2 - 2, (6 : ℝ))) ∈ K ∧
      WithLp.toLp 2 (4 + 2, WithLp.toLp 2 (4 - 2, (6 : ℝ))) ∉ K := by
  have h := perspective_norm_sq_epigraph_iff_soc (3 : ℝ) (t := 2) (by norm_num)
  have heq := h (9 / 2)
  have hlt := h 4
  norm_num [-mem_secondOrderCone, perspective, Real.norm_eq_abs, smul_eq_mul] at heq hlt ⊢
  exact ⟨heq, hlt⟩

/-- The closed cone allows every nonnegative height at the excluded zero-scale origin. -/
theorem perspective_zero_scale {r : ℝ} (hr : 0 ≤ r) :
    WithLp.toLp 2 (r, WithLp.toLp 2 (r, (0 : ℝ))) ∈ K ∧
      ((0 : ℝ), 0) ∉ perspectiveDomain Set.univ := by
  refine ⟨?_, by simp⟩
  simpa only [add_zero, sub_zero, smul_zero] using
    (rotated_norm_sq_iff_mem_secondOrderCone (0 : ℝ) r 0).mp ⟨hr, le_rfl, by simp⟩

/-- The bare quotient inequality can hold at a negative denominator, unlike either model. -/
theorem perspective_negative_scale :
    ‖(1 : ℝ)‖ ^ 2 / (-1) ≤ 0 ∧ ((1 : ℝ), -1) ∉ perspectiveDomain Set.univ ∧
      WithLp.toLp 2 (-1, WithLp.toLp 2 (1, (2 : ℝ))) ∉ K := by
  have h := rotated_norm_sq_iff_mem_secondOrderCone (1 : ℝ) 0 (-1)
  norm_num [-mem_secondOrderCone, smul_eq_mul] at h ⊢
  exact h

/-- At scale one both the domain and the objective recover the original problem. -/
theorem perspective_unit_slice {X : Type*} [AddCommGroup X] [Module ℝ X]
    (S : Set X) (f : X → ℝ) (x : X) :
    ((x, 1) ∈ perspectiveDomain S ↔ x ∈ S) ∧ perspective f (x, 1) = f x := by
  simp

/-- Each endpoint is a valid Jensen inequality even when the two scales differ. -/
theorem perspective_endpoint_weights :
    let p : ℝ × ℝ := (3, 2)
    let q : ℝ × ℝ := (4, 1)
    let f := fun z : ℝ × ℝ => ‖z.1‖ ^ 2 / z.2
    f ((0 : ℝ) • p + (1 : ℝ) • q) ≤ 0 * f p + 1 * f q ∧
      f ((1 : ℝ) • p + (0 : ℝ) • q) ≤ 1 * f p + 0 * f q := by
  intro p q f
  have h := (convexOn_norm_sq_div ℝ).2 (x := p) (by norm_num [p]) (y := q) (by norm_num [q])
  exact ⟨h le_rfl zero_le_one (zero_add 1), h zero_le_one le_rfl (add_zero 1)⟩

/-- Mixing `(1, 2)` and `(3, 2)` gives the diagonal where relative entropy vanishes. -/
theorem perspective_log_midpoint : 0 ≤ Real.log 2 + Real.log (2 / 3) := by
  have hm := convexOn_mul_log_div.2 (x := (1, 2)) (by norm_num) (y := (3, 2)) (by norm_num)
  have h := hm (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [smul_eq_mul, ← mul_assoc] at h
  exact h

/-- A positive scale alone does not give membership in the negative log perspective domain. -/
theorem perspective_log_zero_excluded :
    ((0 : ℝ), 1) ∉ perspectiveDomain (Set.Ioi 0) := by simp

end Optimlib.Examples

#print axioms Optimlib.perspectiveDomain
#print axioms Optimlib.perspective
#print axioms Optimlib.mem_perspectiveDomain
#print axioms Optimlib.perspective_one
#print axioms Optimlib.convex_perspectiveDomain
#print axioms Optimlib.convexOn_perspective
#print axioms Optimlib.perspective_norm_sq
#print axioms Optimlib.convexOn_norm_sq_div
#print axioms Optimlib.perspective_neg_log
#print axioms Optimlib.convexOn_mul_log_div
#print axioms Optimlib.Examples.perspective_norm_sq_epigraph_iff_soc
#print axioms Optimlib.Examples.perspective_soc_threshold
#print axioms Optimlib.Examples.perspective_zero_scale
#print axioms Optimlib.Examples.perspective_negative_scale
#print axioms Optimlib.Examples.perspective_unit_slice
#print axioms Optimlib.Examples.perspective_endpoint_weights
#print axioms Optimlib.Examples.perspective_log_midpoint
#print axioms Optimlib.Examples.perspective_log_zero_excluded
