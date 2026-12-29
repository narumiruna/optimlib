import Optimlib

set_option autoImplicit false

open Metric Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.PolyhedralGrowth

section Hoffman

local notation "D" => Mixed.innerRows (fun _ : Unit ⊕ Unit => (1 : ℝ))
local notation "A" => Mixed.innerRows (fun _ : Unit => (1 : ℝ))
local notation "Z" => (0 : ℝ →L[ℝ] EuclideanSpace ℝ Empty)

private theorem repeated_violation (x : ℝ) :
    ‖(D x)⁺‖ = Real.sqrt 2 * max x 0 := by
  rw [← Real.sqrt_sq (norm_nonneg _), Mixed.norm_posPart_sq, Fintype.sum_sum_type]
  simp only [Fintype.sum_unique, Mixed.innerRows_apply, Real.inner_apply, one_mul, ← two_mul,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq (le_max_right x 0)]

theorem one_equality :
    ∃ M : ℝ, 0 < M ∧ ∀ x, infDist x (Mixed.polyhedron D 0 A 0) ≤
      M * (Real.sqrt 2 * max x 0 + |x|) := by
  obtain ⟨M, hM, h⟩ := Mixed.exists_hoffman_infDist D A
  refine ⟨M, hM, fun x => ?_⟩
  have hA : ‖A x‖ = |x| := by
    rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
    simp [Mixed.innerRows_apply, Real.sqrt_sq_eq_abs]
  simpa only [Mixed.violation, sub_zero, repeated_violation, hA] using
    h 0 0 ⟨0, by simp [Mixed.polyhedron]⟩ x

theorem empty_equalities :
    ∃ M : ℝ, 0 < M ∧ ∀ x, infDist x (Mixed.polyhedron D 0 Z 0) ≤
      M * (Real.sqrt 2 * max x 0) := by
  obtain ⟨M, hM, h⟩ := Mixed.exists_hoffman_infDist D Z
  refine ⟨M, hM, fun x => ?_⟩
  simpa only [Mixed.violation_zero_eq, sub_zero, repeated_violation] using
    h 0 0 ⟨0, by simp [Mixed.polyhedron]⟩ x

end Hoffman

local notation "Q" => (fun x : ℝ => x ^ 2 / 2)

private theorem strong : StrongConvexOn univ 1 Q := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := ℝ)) using 1
  ext x
  rw [Real.norm_eq_abs, sq_abs]
  ring

private theorem diff : Differentiable ℝ Q := by fun_prop

section Indicator

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Y" => EuclideanSpace ℝ (Fin 2)
local notation "B" => Mixed.innerRows (fun _ : Fin 2 => (!₂[1, 0, 0] : E))
local notation "L" => (fun x : Y => ‖x‖ ^ 2 / 2)
local notation "C" => Set.ofPred (fun x : E => x 1 = 0)
local notation "G" => convexIndicator C
local notation "S" => minimizers (compositeValue (L ∘ B) G) (effectiveDomain G)

private theorem strong_loss : StrongConvexOn univ 1 L := by
  rw [strongConvexOn_iff_convex]
  convert convexOn_const (0 : ℝ) (convex_univ : Convex ℝ (univ : Set Y)) using 1
  ext x
  ring

private theorem diff_loss : Differentiable ℝ L := by
  simp_rw [div_eq_mul_inv]
  exact (differentiable_id.norm_sq ℝ).mul_const _

private theorem predict (x : E) (i : Fin 2) : B x i = x 0 := by
  simp [Mixed.innerRows_apply, PiLp.inner_apply, Fin.sum_univ_three]

private theorem predict_zero (x : E) : B x = 0 ↔ x 0 = 0 := by
  simp [PiLp.ext_iff, predict]

private theorem plane_polyhedral : IsPolyhedralFunction G := by
  apply isPolyhedralFunction_convexIndicator_iff.mpr
  apply isPolyhedralSet_iff_exists_polyhedron.mpr
  let A := Mixed.innerRows (fun _ : Unit => (1 : ℝ))
  refine ⟨Empty, Unit, inferInstance, inferInstance, 0, 0,
    (A.comp (EuclideanSpace.proj 1)), 0, ?_⟩
  ext x
  simp [Mixed.polyhedron, PiLp.ext_iff, A, Mixed.innerRows_apply, EuclideanSpace.proj]

private theorem plane_proper : IsProperFunction G :=
  isProperFunction_convexIndicator_iff.mpr ⟨0, rfl⟩

private theorem plane_zero : (0 : E) ∈ S := by
  rw [effectiveDomain_convexIndicator]
  refine ⟨rfl, isMinOn_iff.mpr fun x hx => ?_⟩
  rw [compositeValue, compositeValue, convexIndicator_of_mem hx,
    convexIndicator_of_mem (show (0 : E) ∈ C from rfl)]
  simp only [Function.comp_apply, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, EReal.toReal_zero, add_zero]
  positivity

theorem plane_solutions : S = {x : E | x 1 = 0 ∧ x 0 = 0} := by
  ext x
  rw [plane_polyhedral.mem_minimizers_iff_residual plane_proper one_pos strong_loss diff_loss
    plane_zero, effectiveDomain_convexIndicator, map_zero, predict_zero]
  refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
  have hx : B x = 0 := (predict_zero x).mpr h.2
  simp [polyhedralResidual, hx, convexIndicator_of_mem (show x ∈ C from h.1),
    convexIndicator_of_mem (show (0 : E) ∈ C from rfl)]

theorem nonunique_solutions_unique_predictions :
    (0 : E) ∈ S ∧ (!₂[0, 0, 1] : E) ∈ S ∧ (!₂[0, 0, 1] : E) ≠ 0 ∧
      ¬ Function.Injective B ∧ ¬ Function.Surjective B ∧ ∀ x ∈ S, ∀ y ∈ S, B x = B y := by
  have hne : (!₂[0, 0, 1] : E) ≠ 0 := fun h => one_ne_zero (congrArg (fun x : E => x 2) h)
  rw [plane_solutions]
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hne, fun hi => hne (hi ?_), ?_, fun x hx y hy => ?_⟩
  · rw [map_zero, predict_zero]
    rfl
  · intro hs
    obtain ⟨x, hx⟩ := hs (!₂[0, 1] : Y)
    have he := (predict x 0).trans (predict x 1).symm
    rw [hx] at he
    exact zero_ne_one he
  · rw [(predict_zero x).mpr hx.2, (predict_zero y).mpr hy.2]

theorem unbounded_solutions : ¬ Bornology.IsBounded S := by
  rw [plane_solutions]
  intro h
  obtain ⟨r, hr⟩ := h.exists_norm_le
  let x : E := !₂[0, 0, r + 1]
  have hle := (PiLp.norm_apply_le x 2).trans (hr x ⟨rfl, rfl⟩)
  exact (lt_add_one r).not_ge ((le_abs_self _).trans hle)

theorem plane_growth {c : ℝ} (hc : 0 ≤ c) :
    ∃ α : ℝ, 0 < α ∧ HasCompositeQuadraticGrowth (L ∘ B) G 0 α c := by
  apply plane_polyhedral.exists_compositeQuadraticGrowth plane_proper one_pos strong_loss diff_loss
    plane_zero
  simpa [compositeValue, convexIndicator_of_mem (show (0 : E) ∈ C from rfl)] using hc

end Indicator

local notation "B" => (0 : ℝ →L[ℝ] ℝ)
local notation "F" => (Q ∘ B)

section AbsoluteValue

local notation "G" => (fun x : ℝ => ((|x| : ℝ) : EReal))
local notation "S" => minimizers (compositeValue F G) (effectiveDomain G)

private theorem abs_solutions : S = {0} := by
  ext x
  simp [mem_minimizers_iff, isMinOn_iff, effectiveDomain, compositeValue]
  refine ⟨fun h => ?_, fun h y => by rw [h, abs_zero]; exact abs_nonneg y⟩
  simpa using h 0

theorem repeated_absolute_rows :
    ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, infDist x S ≤ M * 2 * |x| := by
  let I := ContinuousLinearMap.id ℝ ℝ
  let a : Bool × Bool → ℝ →L[ℝ] ℝ := fun i => if i.1 then I else -I
  let b := fun _ : Bool × Bool => (0 : ℝ)
  have ha (x : ℝ) (_ : x ∈ effectiveDomain G) : (G x).toReal = ⨆ i, a i x + b i := by
    apply eq_of_forall_ge_iff
    intro t
    rw [ciSup_le_iff (Finite.bddAbove_range _)]
    simp [a, b, I, Bool.forall_bool, abs_le, neg_le, and_comm]
  have hp : (0 : ℝ) ∈ S := by rw [abs_solutions]; exact rfl
  obtain ⟨M, hM, h⟩ := isPolyhedralFunction_abs.exists_hoffman_residual
    (isProperFunction_coe _) one_pos strong diff hp ha
  refine ⟨M, hM, fun x => ?_⟩
  have hs : Real.sqrt 4 = 2 := by
    convert Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) using 2
    norm_num
  simpa [polyhedralResidual, hs] using (h x (EReal.coe_ne_top _)).2

theorem abs_explicit_growth {c : ℝ} (hc : 0 ≤ c) :
    HasCompositeQuadraticGrowth F G 0 (2 / (Real.sqrt 2 + Real.sqrt c) ^ 2) c := by
  have hp : (0 : ℝ) ∈ S := by rw [abs_solutions]; exact rfl
  have hc' : compositeValue F G 0 ≤ c := by simpa [compositeValue] using hc
  have hK (x : ℝ) (_ : x ∈ effectiveDomain G) :
      infDist x S ≤ 1 * (‖B (x - 0)‖ + polyhedralResidual B Q G 0 x) := by
    rw [abs_solutions, infDist_singleton]
    simp [Real.norm_eq_abs, polyhedralResidual]
  simpa [compositeValue] using isPolyhedralFunction_abs.compositeQuadraticGrowth
    (isProperFunction_coe _) one_pos strong diff hp hc' one_pos hK

theorem zero_radius : HasCompositeQuadraticGrowth F G 0 1 0 := by
  simpa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using abs_explicit_growth (le_refl 0)

theorem abs_no_uniform_growth {α : ℝ} (hα : 0 < α) :
    ¬ ∀ c : ℝ, 0 ≤ c → HasCompositeQuadraticGrowth F G 0 α c := by
  intro h
  have hp : 0 < 4 / α := by positivity
  have hx : 4 / α ∈ compositeSublevel F G (4 / α) :=
    ⟨EReal.coe_ne_top _, by simp [compositeValue, abs_of_pos hp]⟩
  have hle := (h _ hp.le).2 _ hx
  rw [abs_solutions, infDist_singleton] at hle
  simp [Real.norm_eq_abs, compositeValue, abs_of_pos hp] at hle
  field_simp at hle
  rw [sq_abs] at hle
  linarith only [hle, sq_pos_of_pos hα]

end AbsoluteValue

section Quartic

local notation "G" => (fun x : ℝ => ((x ^ 4 : ℝ) : EReal))
local notation "S" => minimizers (compositeValue F G) (effectiveDomain G)

private theorem quartic_solutions : S = {0} := by
  ext x
  simp [mem_minimizers_iff, isMinOn_iff, effectiveDomain, compositeValue, -EReal.coe_pow]
  refine ⟨fun h => ?_, fun h y => by rw [h, zero_pow (by decide : 4 ≠ 0)]; positivity⟩
  have hle : x ^ 4 ≤ 0 := by simpa using h 0
  exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp (le_antisymm hle (by positivity))

private theorem small_quartic {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    ∃ x : ℝ, 0 < x ∧ x < r ∧ x ^ 4 < r ∧ x ^ 4 < α * x ^ 2 / 2 := by
  let x := min (min (r / 2) (α / 4)) 1
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := min_le_right _ _
  have hxr : x < r := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr)
  refine ⟨x, hx, hxr, (pow_le_of_le_one hx.le hx1 (by decide)).trans_lt hxr, ?_⟩
  have hxα : x ≤ α / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hs : x ^ 2 < α / 2 := by
    linarith only [pow_le_of_le_one hx.le hx1 (by decide : 2 ≠ 0), hxα, hα]
  linarith only [mul_lt_mul_of_pos_right hs (sq_pos_of_pos hx)]

theorem quartic_no_growth {α c : ℝ} (hα : 0 < α) (hc : 0 < c) :
    ¬ HasCompositeQuadraticGrowth F G 0 α c := by
  intro h
  obtain ⟨x, hx, _, hxc, hlt⟩ := small_quartic hα hc
  have hle := h.2 x ⟨EReal.coe_ne_top _, by simpa [compositeValue, -EReal.coe_pow] using hxc.le⟩
  rw [quartic_solutions, infDist_singleton] at hle
  apply hlt.not_ge
  simpa [Real.norm_eq_abs, compositeValue, abs_of_pos hx, -EReal.coe_pow] using hle

theorem quartic_no_local_growth (α : ℝ) :
    ¬ HasLocalQuadraticGrowth (compositeObjective F G) 0 α := by
  rw [hasLocalQuadraticGrowth_compositeObjective_iff (isProperFunction_coe _)]
  rintro ⟨_, hα, r, hr, h⟩
  obtain ⟨x, hx, hxr, _, hlt⟩ := small_quartic hα hr
  have hd : dist x 0 < r := by simpa [Real.norm_eq_abs, abs_of_pos hx] using hxr
  have hle := h x hd (EReal.coe_ne_top _)
  rw [quartic_solutions, infDist_singleton] at hle
  apply hlt.not_ge
  simpa [Real.norm_eq_abs, compositeValue, abs_of_pos hx, -EReal.coe_pow] using hle

theorem quartic_nonpolyhedral : IsProperFunction G ∧ Convex ℝ (realEpigraph G) ∧
    LowerSemicontinuous G ∧ ¬ IsPolyhedralFunction G := by
  refine ⟨isProperFunction_coe _, convex_realEpigraph_coe_iff.mpr (Even.convexOn_pow (by decide)),
    (continuous_coe_real_ereal.comp (continuous_id.pow 4)).lowerSemicontinuous, fun h => ?_⟩
  have hp : (0 : ℝ) ∈ S := by rw [quartic_solutions]; exact rfl
  obtain ⟨α, hα, hq⟩ := h.exists_compositeQuadraticGrowth (isProperFunction_coe _) one_pos
    strong diff hp (c := 1) (by simp [compositeValue])
  exact quartic_no_growth hα one_pos hq

end Quartic

end Optimlib.Examples.PolyhedralGrowth

#print axioms Optimlib.IsPolyhedralFunction.convex
#print axioms Optimlib.IsPolyhedralFunction.lowerSemicontinuous
#print axioms Optimlib.IsPolyhedralSet.exists_hoffman_rows
#print axioms Optimlib.polyhedralResidual
#print axioms Optimlib.IsPolyhedralFunction.optimality_support
#print axioms Optimlib.IsPolyhedralFunction.polyhedralResidual_nonneg
#print axioms Optimlib.IsPolyhedralFunction.polyhedralResidual_gap_le
#print axioms Optimlib.IsPolyhedralFunction.mem_minimizers_iff_residual
#print axioms Optimlib.IsPolyhedralFunction.residual_row_le
#print axioms Optimlib.IsPolyhedralFunction.minimizers_eq_rows
#print axioms Optimlib.IsPolyhedralFunction.exists_hoffman_residual
#print axioms Optimlib.IsPolyhedralFunction.exists_residual_errorBound
#print axioms Optimlib.IsPolyhedralFunction.compositeQuadraticGrowth
#print axioms Optimlib.IsPolyhedralFunction.exists_compositeQuadraticGrowth
#print axioms Optimlib.Examples.PolyhedralGrowth.one_equality
#print axioms Optimlib.Examples.PolyhedralGrowth.empty_equalities
#print axioms Optimlib.Examples.PolyhedralGrowth.plane_solutions
#print axioms Optimlib.Examples.PolyhedralGrowth.nonunique_solutions_unique_predictions
#print axioms Optimlib.Examples.PolyhedralGrowth.unbounded_solutions
#print axioms Optimlib.Examples.PolyhedralGrowth.plane_growth
#print axioms Optimlib.Examples.PolyhedralGrowth.repeated_absolute_rows
#print axioms Optimlib.Examples.PolyhedralGrowth.abs_explicit_growth
#print axioms Optimlib.Examples.PolyhedralGrowth.zero_radius
#print axioms Optimlib.Examples.PolyhedralGrowth.abs_no_uniform_growth
#print axioms Optimlib.Examples.PolyhedralGrowth.quartic_no_growth
#print axioms Optimlib.Examples.PolyhedralGrowth.quartic_no_local_growth
#print axioms Optimlib.Examples.PolyhedralGrowth.quartic_nonpolyhedral
