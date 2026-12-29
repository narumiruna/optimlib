import Optimlib

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib.Examples.RestrictedGrowth

universe u

theorem embedded_chart_growth {H E : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : H → ℝ} {M : Set H} {p : H} {φ : E → H} {ψ : H → E}
    (hm : IsLocalMinOn F M p) (hc : IsEmbeddedChartAt M p φ ψ)
    (hf : ContDiffAt ℝ 2 (F ∘ φ) 0)
    (hpos : ∀ d : E, d ≠ 0 → 0 < directionalSecond (F ∘ φ) 0 d) :
    HasQuadraticGrowthOn F M p :=
  hasQuadraticGrowthOn_of_chart hm (hc.smooth.differentiableAt (by norm_num)) hc.center
    hc.mapsTo hc.inverse hc.right_inv hf hpos

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

def parabola : Set Plane := {w | w 1 = w 0 ^ 2}

noncomputable def curve (z : ℝ) : Plane := !₂[z, z ^ 2]

theorem curve_chart : IsEmbeddedChartAt parabola 0 curve (EuclideanSpace.proj 0) := by
  have hs : ContDiffAt ℝ 2 curve 0 := by
    rw [contDiffAt_piLp]
    intro i
    fin_cases i
    · exact contDiffAt_id
    · exact contDiffAt_id.pow 2
  let π : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he : π ∘ curve = id := rfl
  refine ⟨?_, hs, ?_, .of_forall fun _ => rfl, π.continuous.continuousWithinAt,
    .of_forall fun _ => rfl, ?_⟩
  · ext i
    fin_cases i <;> simp [curve]
  · have h := fderiv_comp 0 π.differentiableAt (hs.differentiableAt (by norm_num))
    rw [he, fderiv_id] at h
    intro x y hxy
    change ContinuousLinearMap.id ℝ ℝ x = ContinuousLinearMap.id ℝ ℝ y
    rw [h, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hxy]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change curve (x 0) = x
    ext i
    fin_cases i
    · rfl
    · exact (show x 1 = x 0 ^ 2 from hx).symm

noncomputable def height : Plane →L[ℝ] ℝ := EuclideanSpace.proj 1

theorem curved_growth :
    (∀ d : Plane, directionalSecond height 0 d = 0) ∧
      (∀ d : ℝ, directionalSecond (height ∘ curve) 0 d = 2 * d ^ 2) ∧
      HasQuadraticGrowthOn height parabola 0 := by
  have he : height ∘ curve = (⇑(QuadraticMap.sq : QuadraticMap ℝ ℝ ℝ)) := by
    funext z
    change z ^ 2 = _
    rw [QuadraticMap.sq_apply, sq]
  have hq (d : ℝ) : directionalSecond (height ∘ curve) 0 d = 2 * d ^ 2 := by
    rw [he, directionalSecond_quadraticMap, QuadraticMap.sq_apply, smul_eq_mul, sq]
  refine ⟨?_, hq, embedded_chart_growth ?_ curve_chart ?_ ?_⟩
  · intro d
    have hd : fderiv ℝ height = fun _ => height := funext fun _ => height.fderiv
    rw [directionalSecond_apply, hd, fderiv_const_apply]
    rfl
  · filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 ≤ x 1
    exact (sq_nonneg (x 0)).trans_eq (show x 1 = x 0 ^ 2 from hx).symm
  · rw [he]
    exact (contDiff_quadraticMap _).contDiffAt
  · intro d hd
    rw [hq]
    exact mul_pos two_pos (sq_pos_of_ne_zero hd)

end Optimlib.Examples.RestrictedGrowth

#print axioms Optimlib.hasQuadraticGrowthOn_of_chart
#print axioms Optimlib.Examples.RestrictedGrowth.embedded_chart_growth
#print axioms Optimlib.Examples.RestrictedGrowth.parabola
#print axioms Optimlib.Examples.RestrictedGrowth.curve
#print axioms Optimlib.Examples.RestrictedGrowth.curve_chart
#print axioms Optimlib.Examples.RestrictedGrowth.height
#print axioms Optimlib.Examples.RestrictedGrowth.curved_growth
