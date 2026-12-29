import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.ConjugatePerspective

private noncomputable def square (x : ℝ) : EReal := ↑(‖x‖ ^ 2)

private theorem square_proper : IsProperFunction square :=
  isProperFunction_coe (fun x : ℝ => ‖x‖ ^ 2)

private theorem square_closed : LowerSemicontinuous square :=
  (continuous_coe_real_ereal.comp (continuous_norm.pow 2)).lowerSemicontinuous

private theorem square_convex : Convex ℝ (realEpigraph square) :=
  convex_realEpigraph_coe_iff.mpr (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2)

private theorem square_biconjugate :
    fenchelConjugate (fenchelConjugate (extendedPerspective square)) = closedPerspective square :=
  fenchelConjugate_fenchelConjugate_extendedPerspective square_proper square_convex square_closed

theorem positive_time (x : ℝ) {t : ℝ} (ht : 0 < t) :
    extendedPerspective square (WithLp.toLp 2 (x, t)) = (↑(‖x‖ ^ 2 / t) : EReal) ∧
    fenchelConjugate (fenchelConjugate (extendedPerspective square)) (WithLp.toLp 2 (x, t)) =
      (↑(‖x‖ ^ 2 / t) : EReal) := by
  have h : extendedPerspective square (WithLp.toLp 2 (x, t)) = (↑(‖x‖ ^ 2 / t) : EReal) := by
    exact (extendedPerspective_coe (fun y : ℝ => ‖y‖ ^ 2) (WithLp.toLp 2 (x, t)) ht).trans
      (congrArg Real.toEReal (perspective_norm_sq x ht))
  rw [square_biconjugate]
  exact ⟨h, by simpa [closedPerspective, ht.ne'] using h⟩

theorem dual_boundary (s : ℝ) :
    fenchelConjugate (extendedPerspective square) (WithLp.toLp 2 (2, s)) =
      if s ≤ -1 then 0 else ⊤ := by
  have h : fenchelConjugate square 2 = (↑(1 : ℝ) : EReal) := by
    refine le_antisymm (fenchelConjugate_le_coe_iff.mpr fun x => ?_) ?_
    · rw [square, EReal.coe_le_coe_iff, Real.inner_apply, Real.norm_eq_abs, sq_abs]
      linarith [sq_nonneg (x - 1)]
    · have h₁ := inner_sub_le_fenchelConjugate square 1 2
      rw [square, ← EReal.coe_sub, Real.inner_apply, norm_one] at h₁
      norm_num at h₁ ⊢
      exact h₁
  rw [fenchelConjugate_extendedPerspective square_proper]
  have hq : WithLp.toLp 2 ((2 : ℝ), s) ∈
      {q : WithLp 2 (ℝ × ℝ) | fenchelConjugate square q.fst + (q.snd : EReal) ≤ 0} ↔ s ≤ -1 := by
    change fenchelConjugate square 2 + (s : EReal) ≤ 0 ↔ _
    rw [h, ← EReal.coe_add, EReal.coe_nonpos]
    constructor <;> intro hs <;> linarith
  split
  · rename_i hs
    exact convexIndicator_of_mem (hq.mpr hs)
  · rename_i hs
    exact convexIndicator_of_notMem (mt hq.mp hs)

theorem zero_time_origin :
    extendedPerspective square 0 = ⊤ ∧ closedPerspective square 0 = 0 ∧
    fenchelConjugate (fenchelConjugate (extendedPerspective square)) 0 = 0 := by
  rw [square_biconjugate]
  simp [closedPerspective, extendedPerspective, recessionFunction_zero square_proper
    square_convex square_closed]

theorem zero_time_nonzero {x : ℝ} (hx : x ≠ 0) :
    fenchelConjugate (fenchelConjugate (extendedPerspective square))
        (WithLp.toLp 2 (x, (0 : ℝ))) = ⊤ := by
  rw [square_biconjugate]
  simp only [closedPerspective, WithLp.toLp_snd, WithLp.toLp_fst, ↓reduceIte]
  apply top_unique
  apply EReal.le_of_forall_lt_iff_le.mp
  intro r hr
  let y := (r + 1) / (2 * x)
  have hy : y * (2 * x) = r + 1 := div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hx)
  have h := recessionFunction_le_coe_iff.mp hr.le y (EReal.coe_ne_top _)
  rw [square, square, ← EReal.coe_add, EReal.coe_le_coe_iff, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs] at h
  nlinarith [sq_nonneg x]

theorem negative_time (x : ℝ) {t : ℝ} (ht : t < 0) :
    fenchelConjugate (fenchelConjugate (extendedPerspective square))
      (WithLp.toLp 2 (x, t)) = ⊤ := by
  rw [square_biconjugate]
  simp [closedPerspective, extendedPerspective, ht.ne, ht.not_gt]

theorem empty_domain_exception :
    let f := fun _ : ℝ => (⊤ : EReal)
    ¬ IsProperFunction f ∧ fenchelConjugate (extendedPerspective f) 0 = ⊥ ∧
    convexIndicator {q : WithLp 2 (ℝ × ℝ) |
      fenchelConjugate f q.fst + (q.snd : EReal) ≤ 0} 0 = 0 := by
  intro f
  have he (p : WithLp 2 (ℝ × ℝ)) : extendedPerspective f p = ⊤ := by
    rw [extendedPerspective]
    split
    · rename_i ht
      exact EReal.coe_mul_top_of_pos ht
    · rfl
  refine ⟨fun h => ?_, by simp [fenchelConjugate, he], convexIndicator_of_mem ?_⟩
  · obtain ⟨x, hx⟩ := h.nonempty
    exact hx rfl
  · simp [fenchelConjugate, f]

end Optimlib.Examples.ConjugatePerspective

#print axioms Optimlib.extendedPerspective_coe
#print axioms Optimlib.IsProperFunction.extendedPerspective
#print axioms Optimlib.fenchelConjugate_extendedPerspective
#print axioms Optimlib.fenchelConjugate_fenchelConjugate_extendedPerspective
#print axioms Optimlib.Examples.ConjugatePerspective.positive_time
#print axioms Optimlib.Examples.ConjugatePerspective.dual_boundary
#print axioms Optimlib.Examples.ConjugatePerspective.zero_time_origin
#print axioms Optimlib.Examples.ConjugatePerspective.zero_time_nonzero
#print axioms Optimlib.Examples.ConjugatePerspective.negative_time
#print axioms Optimlib.Examples.ConjugatePerspective.empty_domain_exception
