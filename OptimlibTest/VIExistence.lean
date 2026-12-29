/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Fixed points and compact variational inequalities

These examples check degenerate dimensions, nonuniqueness and the roles of convexity,
continuity and compactness.
-/

set_option autoImplicit false

namespace Optimlib.Examples.VIExistence

/-- Any permutation of the coordinates preserves some probability vector. -/
theorem permutation_fixedPoint {d : ℕ} (σ : Equiv.Perm (Fin (d + 1))) :
    ∃ x ∈ probabilitySimplex (Fin (d + 1)), ∀ i, x (σ i) = x i := by
  let f (x : EuclideanSpace ℝ (Fin (d + 1))) := WithLp.toLp 2 (fun i => x (σ i))
  have hf : Continuous f := by unfold f; fun_prop
  have hm : Set.MapsTo f (probabilitySimplex _) (probabilitySimplex _) := fun x hx =>
    ⟨fun i => hx.1 (σ i), (Equiv.sum_comp σ x.ofLp).trans hx.2⟩
  obtain ⟨x, hx, he⟩ := exists_fixedPoint_probabilitySimplex hf.continuousOn hm
  exact ⟨x, hx, fun i => congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) => z i) he⟩

local notation "Point" => EuclideanSpace ℝ (Fin 0)

/-- In ambient dimension zero, both existence results apply to any map. -/
theorem zero_dimension (f : Point → Point) :
    (∃ x, f x = x) ∧ ∃ x, IsVISolution Set.univ f x := by
  have hf : ContinuousOn f Set.univ := continuous_of_discreteTopology.continuousOn
  obtain ⟨x, _, hx⟩ := exists_fixedPoint_compact_convex Set.univ_nonempty isCompact_univ
    convex_univ hf (Set.mapsTo_univ f _)
  exact ⟨⟨x, hx⟩, exists_isVISolution_compact_convex Set.univ_nonempty isCompact_univ
    convex_univ hf⟩

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Reflection swaps the ends of the segment `x₀ + x₁ = 1` in the nonnegative quadrant.
The ambient two-dimensional theorem recovers its midpoint. -/
theorem embedded_segment_reflection :
    let f := fun x : Plane => WithLp.toLp 2 (fun _ : Fin 2 => (1 : ℝ)) - x
    ∃ x ∈ probabilitySimplex (Fin 2), f x = x ∧ ∀ i, x i = 1 / 2 := by
  intro f
  have hm : Set.MapsTo f (probabilitySimplex (Fin 2)) (probabilitySimplex (Fin 2)) := by
    intro x hx
    simp only [mem_probabilitySimplex, Fin.forall_fin_two, Fin.sum_univ_two, f,
      PiLp.sub_apply] at hx ⊢
    obtain ⟨⟨h₀, h₁⟩, hs⟩ := hx
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨x, hx, hfix⟩ := exists_fixedPoint_compact_convex (probabilitySimplex_nonempty _)
    (isCompact_probabilitySimplex _) (convex_probabilitySimplex _) (f := f)
    (continuousOn_const.sub continuousOn_id) hm
  refine ⟨x, hx, hfix, fun i => ?_⟩
  have he : 1 - x i = x i := congrArg (fun z : Plane => z i) hfix
  linarith

/-- Keeping just the two endpoints destroys the fixed point. -/
theorem endpoint_swap_no_fixedPoint :
    let C : Set ℝ := {0, 1}
    let f := fun x : ℝ => 1 - x
    IsCompact C ∧ ContinuousOn f C ∧ Set.MapsTo f C C ∧ ¬ ∃ x ∈ C, f x = x := by
  intro C f
  refine ⟨((Set.finite_singleton _).insert _).isCompact, continuousOn_const.sub continuousOn_id,
    ?_, ?_⟩
  · intro x hx
    obtain rfl | rfl : x = 0 ∨ x = 1 := by simpa [C] using hx
    · simp [C, f]
    · simp [C, f]
  · simp [C, f]

/-- The decreasing affine field is continuous but has exactly three VI solutions. -/
theorem interval_three_solutions :
    let C := Set.Icc (0 : ℝ) 1
    let F := fun x : ℝ => 1 / 2 - x
    ContinuousOn F C ∧ {x | IsVISolution C F x} = {0, 1 / 2, 1} := by
  intro C F
  refine ⟨continuousOn_const.sub continuousOn_id, ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    rcases lt_trichotomy x (1 / 2) with hl | he | hr
    · left
      have h₀ := h 0 (by simp [C])
      rw [Real.inner_apply] at h₀
      exact le_antisymm (sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (sub_pos.mpr hl)).mp h₀)) hx.1
    · exact Or.inr (Or.inl he)
    · right; right
      refine le_antisymm hx.2 (le_of_not_gt fun hlt => ?_)
      have h₁ := h 1 (by simp [C])
      rw [Real.inner_apply] at h₁
      exact (mul_neg_of_neg_of_pos (sub_neg.mpr hr) (sub_pos.mpr hlt)).not_ge h₁
  · rintro (rfl | rfl | rfl)
    · refine ⟨by simp [C], fun y hy => ?_⟩
      rw [Real.inner_apply]
      exact mul_nonneg (by norm_num [F]) (sub_nonneg.mpr hy.1)
    · exact ⟨by norm_num [C], by simp [F]⟩
    · refine ⟨by simp [C], fun y hy => ?_⟩
      rw [Real.inner_apply]
      exact mul_nonneg_of_nonpos_of_nonpos (by norm_num [F]) (sub_nonpos.mpr hy.2)

/-- At the jump the field takes the right-hand value, so neither half contains a solution. -/
theorem jump_no_solution :
    let C := Set.Icc (0 : ℝ) 1
    let F := fun x : ℝ => if x < 1 / 2 then (-1 : ℝ) else 1
    (¬ ∃ x, IsVISolution C F x) ∧ ¬ ContinuousOn F C := by
  intro C F
  have hn : ¬ ∃ x, IsVISolution C F x := by
    rintro ⟨x, _, h⟩
    by_cases hx : x < 1 / 2
    · have h₁ := h 1 (by simp [C])
      simp only [F, ite_eq_left hx, Real.inner_apply] at h₁
      linarith
    · have h₀ := h 0 (by simp [C])
      simp only [F, ite_eq_right hx, Real.inner_apply] at h₀
      linarith
  exact ⟨hn, fun hf => hn (exists_isVISolution_compact_convex (Set.nonempty_Icc.mpr zero_le_one)
    isCompact_Icc (convex_Icc _ _) hf)⟩

/-- On the full line even the continuous constant field `1` has no solution. -/
theorem full_line_no_solution :
    let F := fun _ : ℝ => (1 : ℝ)
    Continuous F ∧ ¬ ∃ x, IsVISolution Set.univ F x := by
  intro F
  refine ⟨continuous_const, ?_⟩
  rintro ⟨x, _, h⟩
  have hleft := h (x - 1) (Set.mem_univ _)
  rw [Real.inner_apply] at hleft
  unfold F at hleft
  linarith

end Optimlib.Examples.VIExistence

#print axioms Optimlib.isCompact_probabilitySimplex
#print axioms Optimlib.exists_fixedPoint_probabilitySimplex
#print axioms Optimlib.exists_fixedPoint_compact_convex
#print axioms Optimlib.exists_isVISolution_compact_convex
#print axioms Optimlib.Examples.VIExistence.permutation_fixedPoint
#print axioms Optimlib.Examples.VIExistence.zero_dimension
#print axioms Optimlib.Examples.VIExistence.embedded_segment_reflection
#print axioms Optimlib.Examples.VIExistence.endpoint_swap_no_fixedPoint
#print axioms Optimlib.Examples.VIExistence.interval_three_solutions
#print axioms Optimlib.Examples.VIExistence.jump_no_solution
#print axioms Optimlib.Examples.VIExistence.full_line_no_solution
