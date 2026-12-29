/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Recession values, ray quotients and sublevel tests -/

set_option autoImplicit false

open Bornology Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.RecessionFunction

/-- Translating the ray changes the indicator, but not its recession function. -/
theorem translatedRay_indicator :
    recessionFunction (convexIndicator (Ici (2 : ℝ))) = convexIndicator (Ici 0) := by
  funext d
  have hx : (2 : ℝ) ∈ effectiveDomain (convexIndicator (Ici 2)) := by simp
  by_cases hd : 0 ≤ d
  · rw [convexIndicator_of_mem (show d ∈ Ici 0 from hd)]
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_zero, recessionFunction_le_coe_iff, effectiveDomain_convexIndicator]
      intro x hx
      have hy : x + d ∈ Ici (2 : ℝ) := le_add_of_le_of_nonneg hx hd
      simp [hy, hx]
    · refine le_iSup₂_of_le 2 hx ?_
      have hy : 2 + d ∈ Ici (2 : ℝ) := le_add_of_nonneg_right hd
      simp [hy]
  rw [convexIndicator_of_notMem (show d ∉ Ici 0 from hd)]
  refine top_unique (le_iSup₂_of_le 2 hx ?_)
  have hy : 2 + d ∉ Ici (2 : ℝ) := by simpa using hd
  simp [hy]

/-- From `3`, the unit step to the left is feasible, yet longer steps leave the ray.
The supremum is infinite and no real height lifts the direction into the recession cone. -/
theorem translatedRay_infinite_quotient :
    let f := convexIndicator (Ici (2 : ℝ))
    f (3 + (-1)) = 0 ∧ recessionFunction f (-1) = ⊤ ∧
      (⨆ t : ℝ, ⨆ _ : 0 < t, (f (3 + t • (-1)) - f 3) / (t : EReal)) = ⊤ ∧
      ∀ r : ℝ, (-1, r) ∉ recessionCone (realEpigraph f) := by
  intro f
  have hf : IsProperFunction f := isProperFunction_convexIndicator_iff.mpr nonempty_Ici
  have he : realEpigraph f = Ici 2 ×ˢ Ici 0 := by
    ext ⟨x, t⟩
    by_cases hx : 2 ≤ x <;> simp [f, mem_realEpigraph, convexIndicator, hx, EReal.coe_nonneg]
  have hc : Convex ℝ (realEpigraph f) := he.symm ▸ (convex_Ici _).prod (convex_Ici _)
  have hl : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact isClosed_Ici.prod isClosed_Ici
  have hx : (3 : ℝ) ∈ effectiveDomain f := by norm_num [f]
  have ht : recessionFunction f (-1) = ⊤ := by
    unfold f
    rw [translatedRay_indicator]
    exact convexIndicator_of_notMem (by norm_num)
  refine ⟨convexIndicator_of_mem (by norm_num), ht, ?_, fun r => ?_⟩
  · rw [← recessionFunction_eq_iSup_div hf hc hl hx, ht]
  · rw [mem_recessionCone_realEpigraph_iff hf hc hl]
    exact fun h => (EReal.coe_lt_top r).not_ge (ht.ge.trans h)

/-- The affine offset disappears. Both the support and epigraph descriptions give
the same signed linear slope. -/
theorem affine_growth {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] (u : H) (b : ℝ) :
    let f := fun x : H => (↑(⟪u, x⟫ + b) : EReal)
    recessionFunction f = (fun d => ↑⟪u, d⟫) ∧
      supportFunction (effectiveDomain (fenchelConjugate f)) = (fun d => ↑⟪u, d⟫) ∧
      recessionCone (realEpigraph f) = {p : H × ℝ | ⟪u, p.1⟫ ≤ p.2} := by
  intro f
  have hf : IsProperFunction f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph f) := by
    intro x hx y hy a c ha hc hac
    simp only [f, mem_realEpigraph, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff, inner_add_right, real_inner_smul_right] at hx hy ⊢
    linarith only [congrArg (· * b) hac, mul_le_mul_of_nonneg_left hx ha,
      mul_le_mul_of_nonneg_left hy hc]
  have hl : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp
      ((continuous_const.inner continuous_id).add continuous_const)).lowerSemicontinuous
  have h : recessionFunction f = fun d => (⟪u, d⟫ : EReal) := by
    funext d
    simp [f, recessionFunction, mem_effectiveDomain, inner_add_right, ← EReal.coe_sub,
      -EReal.coe_add]
  refine ⟨h, (recessionFunction_eq_supportFunction hf hc hl).symm.trans h, ?_⟩
  rw [← realEpigraph_recessionFunction hf hc hl, h]
  ext p
  exact EReal.coe_le_coe_iff

/-- The absolute value has maximal increment `|d|`, attained already at zero. -/
theorem abs_growth (d : ℝ) :
    recessionFunction (fun x : ℝ => (↑|x| : EReal)) d = ↑|d| := by
  refine le_antisymm (recessionFunction_le_coe_iff.mpr fun x _ => ?_) ?_
  · rw [← EReal.coe_add]
    exact EReal.coe_le_coe (abs_add_le x d)
  · exact le_iSup₂_of_le (0 : ℝ) (EReal.coe_ne_top _) (by simp)

/-- Positive growth bounds all absolute-value sublevels. Every nonempty one has trivial
recession cone, and the finite minimizer supplied by the compactness theorem is zero. -/
theorem abs_levels_and_minimum :
    let f := fun x : ℝ => (↑|x| : EReal)
    (∀ d ≠ 0, 0 < recessionFunction f d) ∧ (∀ r : ℝ, IsBounded {x | f x ≤ (r : EReal)}) ∧
      (∀ r : ℝ, 0 ≤ r → recessionCone {x | f x ≤ (r : EReal)} = {0}) ∧ IsMinOn f univ 0 := by
  intro f
  have hf : IsProperFunction f := ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hc : Convex ℝ (realEpigraph f) := by
    simpa only [f, realEpigraph, Set.mem_univ, true_and, Real.norm_eq_abs, EReal.coe_le_coe_iff]
      using (convexOn_norm (convex_univ (𝕜 := ℝ) (E := ℝ))).convex_epigraph
  have hl : LowerSemicontinuous f :=
    (continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))).lowerSemicontinuous
  have hpos : ∀ d ≠ 0, 0 < recessionFunction f d := fun d hd =>
    (EReal.coe_pos.mpr (abs_pos.mpr hd)).trans_eq (abs_growth d).symm
  refine ⟨hpos, (forall_isBounded_sublevel_iff_recessionFunction_pos hf hc hl).mpr hpos,
    fun r hr => ?_, ?_⟩
  · have hne : {x | f x ≤ (r : EReal)}.Nonempty := ⟨0, by simpa [f, EReal.coe_nonneg] using hr⟩
    rw [recessionCone_sublevel hf hc hl hne]
    ext d
    simp [f, abs_growth, EReal.coe_nonpos, abs_nonpos_iff]
  · obtain ⟨x, _, hx⟩ := exists_isMinOn_of_recessionFunction_pos hf hc hl hpos
    have hx₀ : x = 0 := by
      simpa [f, EReal.coe_nonpos, abs_nonpos_iff] using isMinOn_univ_iff.mp hx 0
    exact hx₀ ▸ hx

/-- An empty negative level of the zero function is bounded. Its zero level is unbounded,
and there is no level that is both bounded and nonempty. -/
theorem zero_empty_level_counterexample :
    let f := fun _ : ℝ => (0 : EReal)
    IsProperFunction f ∧ Convex ℝ (realEpigraph f) ∧ LowerSemicontinuous f ∧
      {x | f x ≤ ↑(-1 : ℝ)} = ∅ ∧ IsBounded {x | f x ≤ ↑(-1 : ℝ)} ∧
      recessionFunction f 1 = 0 ∧ ¬ IsBounded {x | f x ≤ 0} ∧
      ¬ (∃ r : ℝ, {x | f x ≤ (r : EReal)}.Nonempty ∧ IsBounded {x | f x ≤ (r : EReal)}) := by
  intro f
  have hf : IsProperFunction f := ⟨fun _ => EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have hc : Convex ℝ (realEpigraph f) := by
    have he : realEpigraph f = univ ×ˢ Ici 0 := by
      ext p
      simp [f, mem_realEpigraph, EReal.coe_nonneg]
    rw [he]
    exact convex_univ.prod (convex_Ici _)
  have hl : LowerSemicontinuous f := continuous_const.lowerSemicontinuous
  have he : {x | f x ≤ ↑(-1 : ℝ)} = ∅ :=
    eq_empty_of_forall_notMem fun _ h => (by norm_num : ¬ 0 ≤ (-1 : ℝ)) (EReal.coe_nonneg.mp h)
  have hzero : recessionFunction f 1 = 0 := by simp [f, recessionFunction, mem_effectiveDomain]
  have hfail : ¬ ∀ d ≠ 0, 0 < recessionFunction f d :=
    fun h => (h 1 one_ne_zero).ne hzero.symm
  refine ⟨hf, hc, hl, he, he.symm ▸ isBounded_empty, hzero, ?_,
    mt (exists_isBounded_sublevel_iff_recessionFunction_pos hf hc hl).mp hfail⟩
  have hne : {x | f x ≤ ↑(0 : ℝ)}.Nonempty := ⟨0, by simp [f]⟩
  exact mt (isBounded_sublevel_iff_recessionFunction_pos hf hc hl hne).mp hfail

end Optimlib.Examples.RecessionFunction

#print axioms Optimlib.recessionFunction
#print axioms Optimlib.recessionFunction_le_coe_iff
#print axioms Optimlib.mem_recessionCone_realEpigraph_iff
#print axioms Optimlib.realEpigraph_recessionFunction
#print axioms Optimlib.recessionFunction_eq_supportFunction
#print axioms Optimlib.recessionFunction_zero
#print axioms Optimlib.recessionFunction_ne_bot
#print axioms Optimlib.recessionFunction_eq_iSup_div
#print axioms Optimlib.recessionCone_sublevel
#print axioms Optimlib.isBounded_sublevel_iff_recessionFunction_pos
#print axioms Optimlib.forall_isBounded_sublevel_iff_recessionFunction_pos
#print axioms Optimlib.exists_isBounded_sublevel_iff_recessionFunction_pos
#print axioms Optimlib.exists_isMinOn_of_recessionFunction_pos
#print axioms Optimlib.Examples.RecessionFunction.translatedRay_indicator
#print axioms Optimlib.Examples.RecessionFunction.translatedRay_infinite_quotient
#print axioms Optimlib.Examples.RecessionFunction.affine_growth
#print axioms Optimlib.Examples.RecessionFunction.abs_growth
#print axioms Optimlib.Examples.RecessionFunction.abs_levels_and_minimum
#print axioms Optimlib.Examples.RecessionFunction.zero_empty_level_counterexample
