/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Infimal convolution: infinite values, exact splits and nonattainment -/

set_option autoImplicit false

open scoped Pointwise

namespace Optimlib.Examples.InfimalConvolution

/-- The split variable is unrestricted, so even proper inputs can give value `⊥`. -/
theorem linear_zero (x : ℝ) :
    let f : ℝ → EReal := fun y => ↑y
    let g : ℝ → EReal := fun _ => 0
    infimalConvolution f g x = ⊥ ∧ x ∈ effectiveDomain (infimalConvolution f g) ∧
      fenchelConjugate (infimalConvolution f g) = fenchelConjugate f + fenchelConjugate g := by
  intro f g
  have hf : IsProperFunction f := ⟨EReal.coe_ne_bot, 0, EReal.coe_ne_top _⟩
  have hg : IsProperFunction g := isProperFunction_zero ℝ
  refine ⟨eq_bot_iff.mpr ?_, ?_, fenchelConjugate_infimalConvolution hf hg⟩
  · apply EReal.le_of_forall_lt_iff_le.mp
    intro r _
    exact (iInf_le (fun y => f y + g (x - y)) r).trans (by simp [f, g])
  · rw [effectiveDomain_infimalConvolution hf hg]
    exact Set.mem_add.mpr ⟨x, EReal.coe_ne_top _, 0, EReal.zero_ne_top, add_zero _⟩

/-- Two singleton domains allow only one total. All other totals have value `⊤`. -/
theorem incompatible_indicators (a b x : ℝ) (hx : x ≠ a + b) :
    infimalConvolution (convexIndicator {a}) (convexIndicator {b}) x = ⊤ := by
  have ha : IsProperFunction (convexIndicator {a}) := by simp
  have hb : IsProperFunction (convexIndicator {b}) := by simp
  by_contra h
  have hm := mem_effectiveDomain.mpr h
  rw [effectiveDomain_infimalConvolution ha hb, effectiveDomain_convexIndicator,
    effectiveDomain_convexIndicator, Set.singleton_add_singleton] at hm
  exact hx hm

/-- The same quadratic cost for both terms in the split. -/
noncomputable def square (x : ℝ) : EReal := ↑(x ^ 2)

/-- The increment from zero already gives strict growth in every nonzero direction. -/
theorem square_growth (d : ℝ) (hd : d ≠ 0) : 0 < recessionFunction square d := by
  have h : (0 : ℝ) ∈ effectiveDomain square := EReal.coe_ne_top _
  refine lt_of_lt_of_le ?_ (le_iSup₂ (f := fun x (_ : x ∈ effectiveDomain square) =>
    square (x + d) - square x) 0 h)
  simpa [square] using EReal.coe_pos.mpr (sq_pos_of_ne_zero hd)

/-- The recession test guarantees an optimal split at every total. -/
theorem square_attained (x : ℝ) :
    ∃ y, infimalConvolution square square x = square y + square (x - y) := by
  have hp : IsProperFunction square := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph square) := by
    have h : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
    simpa only [realEpigraph, square, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
      using h.convex_epigraph
  have hl : LowerSemicontinuous square :=
    (continuous_coe_real_ereal.comp (continuous_id.pow 2)).lowerSemicontinuous
  obtain ⟨_, _, _, _, hsplit⟩ := infimalConvolution_of_recessionFunction hp hp hc hc hl hl
    (fun d hd => EReal.add_pos (square_growth d hd) (square_growth (-d) (neg_ne_zero.mpr hd)))
  apply hsplit
  rw [effectiveDomain_infimalConvolution hp hp]
  exact Set.mem_add.mpr ⟨x, EReal.coe_ne_top _, 0, EReal.coe_ne_top _, add_zero _⟩

/-- At total two, the unique minimizing split is `1 + 1` and the value is two. -/
theorem square_two :
    infimalConvolution square square 2 = (↑(2 : ℝ) : EReal) ∧
      ∀ y, infimalConvolution square square 2 = square y + square (2 - y) ↔ y = 1 := by
  obtain ⟨y, hy⟩ := square_attained 2
  have hub : infimalConvolution square square 2 ≤ (↑(2 : ℝ) : EReal) := by
    simpa only [square, one_pow, ← EReal.coe_add, one_add_one_eq_two]
      using infimalConvolution_le_add square square 1 1
  have he : infimalConvolution square square 2 = (↑(2 : ℝ) : EReal) := by
    refine hub.antisymm ?_
    rw [hy, square, square, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (y - 1)]
  refine ⟨he, fun z => ?_⟩
  rw [he, square, square, ← EReal.coe_add, EReal.coe_eq_coe_iff]
  exact ⟨fun h => by nlinarith [sq_nonneg (z - 1)], by rintro rfl; norm_num⟩

/-- A positive cost whose values approach zero towards negative infinity. -/
noncomputable def exponential (x : ℝ) : EReal := ↑(Real.exp x)

/-- Even closed convex inputs can fail the strict growth test along `d = -1`. -/
theorem exponential_flat_direction :
    let g : ℝ → EReal := fun _ => 0
    IsProperFunction exponential ∧ IsProperFunction g ∧
    Convex ℝ (realEpigraph exponential) ∧ Convex ℝ (realEpigraph g) ∧
    LowerSemicontinuous exponential ∧ LowerSemicontinuous g ∧
    recessionFunction exponential (-1) + recessionFunction g 1 ≤ 0 := by
  intro g
  refine ⟨⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩, isProperFunction_zero ℝ,
    ?_, convex_realEpigraph_zero ℝ, (continuous_coe_real_ereal.comp Real.continuous_exp).lowerSemicontinuous,
    lowerSemicontinuous_const, ?_⟩
  · simpa only [realEpigraph, exponential, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
      using convexOn_exp.convex_epigraph
  · have h : recessionFunction exponential (-1) ≤ (↑(0 : ℝ) : EReal) := by
      apply recessionFunction_le_coe_iff.mpr
      intro x _
      simp only [exponential, EReal.coe_zero, add_zero, EReal.coe_le_coe_iff, Real.exp_le_exp]
      linarith
    have hz : recessionFunction g 1 ≤ (↑(0 : ℝ) : EReal) :=
      recessionFunction_le_coe_iff.mpr fun _ _ => by simp [g]
    simpa using add_le_add h hz

/-- The infimum is zero at every point, but no split realizes it. -/
theorem exponential_unattained (x : ℝ) :
    infimalConvolution exponential (fun _ => 0) x = 0 ∧
      ¬ ∃ y, infimalConvolution exponential (fun _ => 0) x = exponential y + 0 := by
  have he : infimalConvolution exponential (fun _ => 0) x = 0 := by
    apply le_antisymm
    · apply EReal.le_of_forall_lt_iff_le.mp
      intro r hr
      exact (iInf_le (fun y => exponential y + 0) (Real.log r)).trans
        (by simp [exponential, Real.exp_log (EReal.coe_pos.mp hr)])
    · exact le_iInf fun y => by simpa [exponential] using (Real.exp_pos y).le
  refine ⟨he, ?_⟩
  rintro ⟨y, hy⟩
  rw [he, add_zero] at hy
  exact (EReal.coe_pos.mpr (Real.exp_pos y)).ne hy

/-- Nonattainment prevents closedness of the sum, not the conjugacy identity. -/
theorem exponential_conjugate :
    ¬ IsClosed (realEpigraph exponential + realEpigraph (fun _ : ℝ => 0)) ∧
    fenchelConjugate (infimalConvolution exponential (fun _ => 0)) =
      fenchelConjugate exponential + fenchelConjugate (fun _ => 0) := by
  obtain ⟨hf, hg, _⟩ := exponential_flat_direction
  refine ⟨fun hs => ?_, fenchelConjugate_infimalConvolution hf hg⟩
  obtain ⟨he, hno⟩ := exponential_unattained 0
  refine hno (exists_infimalConvolution_eq_of_realEpigraph (x := 0)
    (realEpigraph_infimalConvolution_of_isClosed hf hg hs) ?_ ?_)
  · rw [mem_effectiveDomain, he]; exact EReal.zero_ne_top
  · rw [he]; exact EReal.zero_ne_bot

end Optimlib.Examples.InfimalConvolution

#print axioms Optimlib.infimalConvolution
#print axioms Optimlib.infimalConvolution_le_add
#print axioms Optimlib.infimalConvolution_lt_iff
#print axioms Optimlib.effectiveDomain_infimalConvolution
#print axioms Optimlib.realEpigraph_add_subset_infimalConvolution
#print axioms Optimlib.mem_realEpigraph_infimalConvolution_iff
#print axioms Optimlib.convex_realEpigraph_infimalConvolution
#print axioms Optimlib.exists_infimalConvolution_eq_of_realEpigraph
#print axioms Optimlib.realEpigraph_infimalConvolution_of_isClosed
#print axioms Optimlib.fenchelConjugate_infimalConvolution
#print axioms Optimlib.isClosed_add_realEpigraph_of_recessionFunction
#print axioms Optimlib.infimalConvolution_of_recessionFunction
#print axioms Optimlib.Examples.InfimalConvolution.linear_zero
#print axioms Optimlib.Examples.InfimalConvolution.incompatible_indicators
#print axioms Optimlib.Examples.InfimalConvolution.square
#print axioms Optimlib.Examples.InfimalConvolution.square_growth
#print axioms Optimlib.Examples.InfimalConvolution.square_attained
#print axioms Optimlib.Examples.InfimalConvolution.square_two
#print axioms Optimlib.Examples.InfimalConvolution.exponential
#print axioms Optimlib.Examples.InfimalConvolution.exponential_flat_direction
#print axioms Optimlib.Examples.InfimalConvolution.exponential_unattained
#print axioms Optimlib.Examples.InfimalConvolution.exponential_conjugate
