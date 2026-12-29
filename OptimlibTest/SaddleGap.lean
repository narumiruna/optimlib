import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.SaddleGap

private noncomputable def slope (x : ℝ) : EReal := ↑x

private noncomputable def quadratic (x : ℝ) : EReal := ↑(‖x‖ ^ 2 / 2 : ℝ)

private noncomputable def scale : ℝ →L[ℝ] ℝ := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ

private theorem slope_proper : IsProperFunction slope := isProperFunction_coe id

private theorem quadratic_data : IsLegendre quadratic := isLegendre_halfNormSq ℝ

private theorem quadratic_star : fenchelConjugate quadratic = quadratic := fenchelConjugate_halfNormSq

theorem signed_saddle (x y : ℝ) :
    IsFenchelSaddle slope quadratic id scale x y ↔ x = -1 / 2 ∧ y = 1 := by
  have hf : ConvexOn ℝ univ (id : ℝ → ℝ) := convexOn_id convex_univ
  have hq : convexSubdiff quadratic y = {y} := by
    apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton
      (convex_realEpigraph_coe_iff.mp (isLegendre_halfNormSq ℝ).convex)).mp
    simpa [Real.norm_eq_abs, sq_abs] using ((hasDerivAt_pow 2 y).div_const 2).hasGradientAt'
  have hs : convexSubdiff slope x = {1} :=
    (hasGradientAt_iff_convexSubdiff_coe_eq_singleton hf).mp (hasDerivAt_id x).hasGradientAt'
  rw [isFenchelSaddle_iff slope_proper (convex_realEpigraph_coe_iff.mpr hf) quadratic_data.proper hf
    differentiable_id, (hasDerivAt_id x).hasGradientAt'.gradient, hs, quadratic_star, hq]
  simp [scale]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem nonneg_with_saddle {X Y : Set ℝ} (hp : -1 / 2 ∈ X) (hq : 1 ∈ Y) (x y : ℝ) :
    0 ≤ restrictedSaddleGap slope quadratic id scale X Y x y := by
  apply restrictedSaddleGap_nonneg ((signed_saddle _ _).mpr ⟨rfl, rfl⟩) hp hq (EReal.coe_ne_top _)
  rw [quadratic_star]
  exact EReal.coe_ne_top _

private theorem saddle_formula (x y : ℝ) :
    saddleValue slope quadratic id scale x y = 2 * x - 2 * x * y - y ^ 2 / 2 := by
  simp [saddleValue, quadratic_star, slope, quadratic, scale, Real.norm_eq_abs, sq_abs]
  ring

theorem negative_without_saddle :
    restrictedSaddleGap slope quadratic id scale {-1 / 2} {3} 0 1 < 0 := by
  rw [restrictedSaddleGap, iSup_singleton, iSup_singleton, EReal.coe_neg', saddle_formula,
    saddle_formula]
  norm_num

theorem finite_full_gap (x : ℝ) :
    let d := restrictedSaddleGap slope quadratic id scale univ univ x 1
    d = ↑((2 * x + 1) ^ 2 / 2 : ℝ) ∧
      d = fenchelGap (fun z => slope z + ↑z) quadratic scale.toLinearMap x 1 := by
  intro d
  refine ⟨le_antisymm (restrictedSaddleGap_le_iff.mpr fun a _ b _ => ?_) ?_, ?_⟩
  · rw [EReal.coe_le_coe_iff, saddle_formula, saddle_formula]
    nlinarith [sq_nonneg (2 * x + b)]
  · refine le_trans ?_ (le_restrictedSaddleGap (mem_univ 0) (mem_univ (-2 * x)))
    rw [EReal.coe_le_coe_iff, saddle_formula, saddle_formula]
    nlinarith
  · have he := restrictedSaddleGap_eq_fenchelGap (A := scale) (h := id) (x := x) (y := 1)
      slope_proper quadratic_data.proper quadratic_data.convex quadratic_data.closed
      (EReal.coe_ne_top _) (by rw [quadratic_star]; exact EReal.coe_ne_top _)
    rw [quadratic_star] at he
    unfold slope quadratic at he
    rw [effectiveDomain_coe, effectiveDomain_coe] at he
    exact he

theorem excluded_outside_domains :
    let f := convexIndicator {(0 : ℝ)}
    let g := fun z : ℝ => (↑|z| : EReal)
    ¬ IsFenchelSaddle f g 0 0 1 0 ∧ ¬ IsFenchelSaddle f g 0 0 0 2 := by
  intro f g
  constructor
  · intro hs
    have hx := hs.1
    simp [f] at hx
  · intro hs
    have hy := hs.2.1
    norm_num [g, fenchelConjugate_abs] at hy

theorem singleton_misses_infinite_gap :
    let f := fun _ : ℝ => (0 : EReal)
    let g := convexIndicator {(0 : ℝ)}
    let h := fun _ : ℝ => (0 : ℝ)
    let A := ContinuousLinearMap.id ℝ ℝ
    IsFenchelSaddle f g h A 0 0 ∧ ¬ IsFenchelSaddle f g h A 1 0 ∧
      restrictedSaddleGap f g h A {0} {0} 1 0 = 0 ∧
      restrictedSaddleGap f g h A (effectiveDomain f) (effectiveDomain (fenchelConjugate g)) 1 0 = ⊤ ∧
      fenchelGap f g A.toLinearMap 1 0 = ⊤ := by
  intro f g h A
  have hf : IsProperFunction f := isProperFunction_zero ℝ
  have hg : IsProperFunction g := by simp [g]
  have hgc : Convex ℝ (realEpigraph g) := convex_realEpigraph_convexIndicator (convex_singleton _)
  have hgl : LowerSemicontinuous g := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact isClosed_singleton.prod isClosed_Ici
  have hg' : fenchelConjugate g = f := by
    funext b
    simp [f, g, fenchelConjugate_convexIndicator, supportFunction]
  have hgap : fenchelGap f g A.toLinearMap 1 0 = ⊤ := by
    rw [fenchelGap, fenchelDual, hg', map_zero, neg_zero, fenchelConjugate_zero]
    simp [f, g, A]
  refine ⟨?_, ?_, ?_, ?_, hgap⟩
  · simp [IsFenchelSaddle, mem_effectiveDomain, saddleValue, hg', f, h, A]
  · intro hs
    have hle := hs.2.2.1 1 (by rw [hg']; exact EReal.zero_ne_top)
    norm_num [saddleValue, hg', f, h, A, Real.inner_apply] at hle
  · simp [restrictedSaddleGap, saddleValue, f, h, A, hg']
  · rw [restrictedSaddleGap_eq_fenchelGap hf hg hgc hgl EReal.zero_ne_top
      (by rw [hg']; exact EReal.zero_ne_top)]
    simpa only [h, EReal.coe_zero, add_zero] using hgap

end Optimlib.Examples.SaddleGap

#print axioms Optimlib.saddleValue
#print axioms Optimlib.restrictedSaddleGap
#print axioms Optimlib.IsFenchelSaddle
#print axioms Optimlib.restrictedSaddleGap_le_iff
#print axioms Optimlib.le_restrictedSaddleGap
#print axioms Optimlib.restrictedSaddleGap_nonneg
#print axioms Optimlib.isFenchelSaddle_iff
#print axioms Optimlib.restrictedSaddleGap_eq_fenchelGap
#print axioms Optimlib.Examples.SaddleGap.signed_saddle
#print axioms Optimlib.Examples.SaddleGap.nonneg_with_saddle
#print axioms Optimlib.Examples.SaddleGap.negative_without_saddle
#print axioms Optimlib.Examples.SaddleGap.finite_full_gap
#print axioms Optimlib.Examples.SaddleGap.excluded_outside_domains
#print axioms Optimlib.Examples.SaddleGap.singleton_misses_infinite_gap
