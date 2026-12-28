/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

/-- Improving one of these two objectives necessarily worsens the other. -/
noncomputable def paretoTradeoff (t : ℝ) (i : Bool) : ℝ := if i then t else -t

/-- Equal positive weights select every point of the tradeoff. -/
theorem paretoTradeoff_positive (x : ℝ) : x ∈ paretoMinimizers paretoTradeoff Set.univ := by
  apply mem_paretoMinimizers_of_weightedObjective (w := fun _ => 1) (fun _ => zero_lt_one)
  refine ⟨Set.mem_univ _, ?_⟩
  simp [isMinOn_iff, weightedObjective, paretoTradeoff]

/-- Recover a supporting weighting from convexity and weak Pareto optimality. -/
theorem paretoTradeoff_supported (x : ℝ) :
    ∃ w : Bool → ℝ, 0 ≤ w ∧ w ≠ 0 ∧
      x ∈ minimizers (weightedObjective paretoTradeoff w) Set.univ := by
  have hc : ConvexOn ℝ Set.univ paretoTradeoff := by
    refine ⟨convex_univ, fun y _ z _ a b _ _ _ i => ?_⟩
    cases i <;> simp [paretoTradeoff]
  exact (mem_weakParetoMinimizers_iff_weightedObjective (convex_paretoUpperImage hc)).mp
    (paretoMinimizers_subset_weakParetoMinimizers _ _ (paretoTradeoff_positive x))

/-- Ignoring the varying objective makes the worse endpoint a scalar minimizer.
Even on a convex segment this gives weak Pareto optimality but not Pareto optimality. -/
theorem pareto_zero_coordinate :
    let F : ℝ → Bool → ℝ := fun t i => if i then t else 0
    let w : Bool → ℝ := fun i => if i then 0 else 1
    let S := Set.Icc (0 : ℝ) 1
    Convex ℝ (paretoUpperImage F S) ∧ 1 ∈ minimizers (weightedObjective F w) S ∧
      1 ∈ weakParetoMinimizers F S ∧ 1 ∉ paretoMinimizers F S ∧
      ¬ ∃ v : Bool → ℝ, (∀ i, 0 < v i) ∧ 1 ∈ minimizers (weightedObjective F v) S := by
  intro F w S
  have hc : ConvexOn ℝ S F := by
    refine ⟨convex_Icc _ _, fun y _ z _ a b _ _ _ i => ?_⟩
    cases i <;> simp [F]
  have hm : 1 ∈ minimizers (weightedObjective F w) S := by
    simp [mem_minimizers_iff, isMinOn_iff, weightedObjective, F, w, S]
  have hw : 0 ≤ w := by intro i; cases i <;> simp [w]
  have hne : w ≠ 0 := fun h => by simpa [w] using congrFun h false
  have hnot : 1 ∉ paretoMinimizers F S := by
    intro h
    apply h.2 0 (by simp [S])
    exact Pi.lt_def.mpr ⟨by intro i; cases i <;> simp [F], true, zero_lt_one⟩
  refine ⟨convex_paretoUpperImage hc, hm,
    mem_weakParetoMinimizers_of_weightedObjective hw hne hm, hnot, ?_⟩
  rintro ⟨_, hv, hmin⟩
  exact hnot (mem_paretoMinimizers_of_weightedObjective hv hmin)

/-- The all-zero weighting does not even guarantee weak Pareto optimality. -/
theorem pareto_all_zero_weights :
    let F : ℝ → Bool → ℝ := fun t _ => t
    let S := Set.Icc (0 : ℝ) 1
    1 ∈ minimizers (weightedObjective F 0) S ∧ 1 ∉ weakParetoMinimizers F S := by
  intro F S
  refine ⟨?_, fun h => h.2 0 (by simp [S]) (fun _ => zero_lt_one)⟩
  simp [mem_minimizers_iff, isMinOn_iff, weightedObjective, S]

/-- The three attainable objective vectors `(2,2)`, `(0,3)` and `(3,0)`. -/
noncomputable def paretoThreePoints : Set (Bool → ℝ) :=
  {fun _ => 2, fun i => if i then 0 else 3, fun i => if i then 3 else 0}

/-- Neither endpoint dominates `(2,2)`. -/
theorem paretoThreePoints_middle : (fun _ => 2) ∈ paretoMinimizers id paretoThreePoints := by
  refine ⟨by simp [paretoThreePoints], ?_⟩
  rintro y (rfl | rfl | hy) h
  · exact lt_irrefl _ h
  · exact (by norm_num : ¬ (3 : ℝ) ≤ 2) (h.le false)
  · rw [Set.mem_singleton_iff.mp hy] at h
    exact (by norm_num : ¬ (3 : ℝ) ≤ 2) (h.le true)

/-- Comparing `(2,2)` with both endpoints forces both nonnegative weights to vanish. -/
theorem paretoThreePoints_unsupported :
    ¬ ∃ w : Bool → ℝ, 0 ≤ w ∧ w ≠ 0 ∧
      (fun _ => 2) ∈ minimizers (weightedObjective id w) paretoThreePoints := by
  rintro ⟨w, hw, hne, hm⟩
  have hl := isMinOn_iff.mp hm.2 (fun i => if i then 0 else 3) (by simp [paretoThreePoints])
  have hr := isMinOn_iff.mp hm.2 (fun i => if i then 3 else 0) (by simp [paretoThreePoints])
  simp [weightedObjective] at hl hr
  apply hne
  funext i
  have ht : 0 ≤ w true := hw true
  have hf : 0 ≤ w false := hw false
  cases i <;> simp only [Pi.zero_apply] <;> linarith

/-- The unsupported Pareto point rules out convexity even of the upper image. -/
theorem paretoThreePoints_nonconvex :
    ¬ Convex ℝ (paretoUpperImage id paretoThreePoints) ∧ ¬ Convex ℝ paretoThreePoints := by
  have h : ¬ Convex ℝ (paretoUpperImage id paretoThreePoints) := fun hc =>
    paretoThreePoints_unsupported (exists_weightedObjective_of_mem_weakParetoMinimizers hc
      (paretoMinimizers_subset_weakParetoMinimizers _ _ paretoThreePoints_middle))
  exact ⟨h, fun hs => h (convex_paretoUpperImage (convexOn_id hs))⟩

end Optimlib.Examples

#print axioms Optimlib.paretoMinimizers
#print axioms Optimlib.weakParetoMinimizers
#print axioms Optimlib.paretoMinimizers_subset_weakParetoMinimizers
#print axioms Optimlib.paretoUpperImage
#print axioms Optimlib.convex_paretoUpperImage
#print axioms Optimlib.weightedObjective
#print axioms Optimlib.mem_paretoMinimizers_of_weightedObjective
#print axioms Optimlib.mem_weakParetoMinimizers_of_weightedObjective
#print axioms Optimlib.exists_weightedObjective_of_mem_weakParetoMinimizers
#print axioms Optimlib.mem_weakParetoMinimizers_iff_weightedObjective
#print axioms Optimlib.Examples.paretoTradeoff
#print axioms Optimlib.Examples.paretoTradeoff_positive
#print axioms Optimlib.Examples.paretoTradeoff_supported
#print axioms Optimlib.Examples.pareto_zero_coordinate
#print axioms Optimlib.Examples.pareto_all_zero_weights
#print axioms Optimlib.Examples.paretoThreePoints
#print axioms Optimlib.Examples.paretoThreePoints_middle
#print axioms Optimlib.Examples.paretoThreePoints_unsupported
#print axioms Optimlib.Examples.paretoThreePoints_nonconvex
