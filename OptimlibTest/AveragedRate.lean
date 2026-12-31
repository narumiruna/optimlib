import Optimlib

set_option autoImplicit false

open Filter Metric Topology

namespace Optimlib.Examples.AveragedRate

theorem identity_rate (w : ℝ) :
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖id^[k] w - w‖ ≤ M * q ^ k := by
  have h : IsAveraged (1 / 2) (id : ℝ → ℝ) :=
    isFirmlyNonexpansive_iff_isAveraged.mp fun x y => (real_inner_self_eq_norm_sq (x - y)).ge
  have hG : IsFiniteUnionOfPolyhedra {r : ℝ × ℝ | id r.1 = r.2} :=
    (IsPolyhedralSet.graph (ContinuousLinearMap.id ℝ ℝ)).isFiniteUnionOfPolyhedra
  obtain ⟨z, _, hz, hr⟩ := h.exists_linearRate_of_polyhedralGraph (p := 0) rfl w hG
  have hw : z = w := tendsto_nhds_unique hz (by simp [Function.iterate_id])
  rwa [hw] at hr

theorem not_arbitrary_fixed_point (k : ℕ) :
    id (0 : ℝ) = 0 ∧ id (1 : ℝ) = 1 ∧
      2 * infDist (id^[k] (1 : ℝ)) {x | id x = x} < ‖id^[k] (1 : ℝ) - 0‖ := by
  rw [infDist_zero_of_mem (by rfl)]
  norm_num [Function.iterate_id]

theorem projection_one_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {s : Set H} (hs : s.Nonempty) (hc : IsClosed s) (hv : Convex ℝ s) (x : H) :
    let T := metricProjection hs hc hv
    HasFixedPointErrorBoundOn T 1 Set.univ ∧ infDist (T x) {u | T u = u} = 0 ∧
      ∀ k : ℕ, T^[k+1] x = T x := by
  intro T
  have hf (y : H) : T (T y) = T y :=
    metricProjection_of_mem hs hc hv (metricProjection_mem hs hc hv y)
  have hb : HasFixedPointErrorBoundOn T 1 Set.univ := by
    refine ⟨⟨T x, hf x⟩, one_pos, fun y _ => ?_⟩
    rw [one_mul, norm_sub_rev, ← dist_eq_norm]
    exact infDist_le_dist_of_mem (hf y)
  have h := isFirmlyNonexpansive_iff_isAveraged.mp (isFirmlyNonexpansive_metricProjection hs hc hv)
  have hle := h.infDist_sq_le_of_errorBoundOn hb (Set.mem_univ x)
  norm_num at hle
  refine ⟨hb, hle, fun k => ?_⟩
  rw [Function.iterate_succ_apply]
  exact Function.IsFixedPt.iterate (hf x) k

theorem product_error_bound (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) :
    ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧ ∀ x, ‖L x‖ < ε →
      infDist x {u | L u = 0} ≤ C * ‖L x‖ := by
  obtain ⟨C, ε, hC, hε, h⟩ :=
    (IsPolyhedralSet.graph L).isFiniteUnionOfPolyhedra.exists_residual_errorBound
  exact ⟨C, ε, hC, hε, fun x => h x (L x) rfl⟩

noncomputable def shrink (x : ℝ) : ℝ := max (x - 1) 0

theorem shrink_averaged : IsAveraged (1 / 2) shrink := by
  rw [← isFirmlyNonexpansive_iff_isAveraged, isFirmlyNonexpansive_iff_reflection]
  have he (x : ℝ) : shrink x + shrink x - x = |x - 1| - 1 := by
    rcases le_total 0 (x - 1) with hx | hx
    · rw [shrink, max_eq_left hx, abs_of_nonneg hx]; ring
    · rw [shrink, max_eq_right hx, abs_of_nonpos hx]; ring
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [he, dist_sub_right, NNReal.coe_one, one_mul, Real.dist_eq]
  simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x - 1) (y - 1)

theorem shrink_graph : IsFiniteUnionOfPolyhedra {r : ℝ × ℝ | shrink r.1 = r.2} := by
  let A := ContinuousLinearMap.fst ℝ ℝ ℝ
  let B := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h₁ := (IsPolyhedralSet.eq (A - B) 1).inter (IsPolyhedralSet.halfSpace (-A) (-1))
  have h₂ := (IsPolyhedralSet.eq B 0).inter (IsPolyhedralSet.halfSpace A 1)
  convert h₁.isFiniteUnionOfPolyhedra.union h₂.isFiniteUnionOfPolyhedra using 1
  ext ⟨x, y⟩
  change max (x - 1) 0 = y ↔ x - y = 1 ∧ -x ≤ -1 ∨ y = 0 ∧ x ≤ 1
  rw [max_eq_iff, sub_nonneg, sub_nonpos, neg_le_neg_iff, sub_eq_iff_eq_add,
    sub_eq_iff_eq_add', eq_comm (a := (0 : ℝ))]

theorem shrink_fixed (x : ℝ) : shrink x = x ↔ x = 0 := by
  rw [shrink, max_eq_iff]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> linarith
  · rintro rfl; norm_num

theorem shrink_eventually :
    ∃ C > (0 : ℝ), ∀ w : ℝ, ∃ N : ℕ, ∀ k ≥ N,
      infDist (shrink^[k] w) {u | shrink u = u} ≤ C * ‖shrink^[k+1] w - shrink^[k] w‖ := by
  obtain ⟨C, _, hε, hb⟩ := shrink_graph.exists_fixedPointErrorBound ((shrink_fixed 0).mpr rfl)
  exact ⟨C, hb.pos, fun w =>
    eventually_atTop.mp (shrink_averaged.eventually_residual_bound w hε hb)⟩

theorem shrink_rate (w : ℝ) :
    Tendsto (fun k : ℕ => shrink^[k] w) atTop (𝓝 0) ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖shrink^[k] w‖ ≤ M * q ^ k := by
  obtain ⟨z, hz, ht, hr⟩ := shrink_averaged.exists_linearRate_of_polyhedralGraph
    ((shrink_fixed 0).mpr rfl) w shrink_graph
  simpa only [(shrink_fixed z).mp hz, sub_zero] using And.intro ht hr

local notation "L" => EuclideanSpace ℝ (Fin 1)

theorem shrink_lcp_residual (x : ℝ) :
    x - shrink x = lcpResidual 0 (!₂[1] : L) 1 (!₂[x] : L) 0 := by
  simp [lcpResidual_apply, shrink]
  rcases le_total x 1 with hx | hx
  · rw [max_eq_right (sub_nonpos.mpr hx), min_eq_left hx, sub_zero]
  · rw [max_eq_left (sub_nonneg.mpr hx), min_eq_right hx, sub_sub_cancel]

theorem no_global_bound (C : ℝ) :
    ∃ x, C * ‖shrink x - x‖ < infDist x {u | shrink u = u} := by
  have hs : {u | shrink u = u} = {0} := Set.ext shrink_fixed
  have hx : 1 ≤ |C| + 1 := le_add_of_nonneg_left (abs_nonneg C)
  have hr : |C| + 1 - shrink (|C| + 1) = 1 := by
    rw [shrink_lcp_residual]
    simp [lcpResidual_apply]
  refine ⟨|C| + 1, ?_⟩
  rw [hs, infDist_singleton, dist_zero_right, norm_sub_rev, hr, norm_one, mul_one,
    Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hx)]
  exact (le_abs_self C).trans_lt (lt_add_one _)

end Optimlib.Examples.AveragedRate

#print axioms Optimlib.FejerMonotone.dist_limit_le_two_mul_infDist
#print axioms Optimlib.HasFixedPointErrorBoundOn
#print axioms Optimlib.IsAveraged.infDist_sq_decrease
#print axioms Optimlib.IsAveraged.infDist_sq_le_of_errorBoundOn
#print axioms Optimlib.IsAveraged.exists_infDist_linearRate_of_eventually
#print axioms Optimlib.IsAveraged.eventually_residual_bound
#print axioms Optimlib.IsAveraged.exists_linearRate_of_eventually
#print axioms Optimlib.IsAveraged.exists_linearRate_of_residual_bound
#print axioms Optimlib.IsFiniteUnionOfPolyhedra.exists_residual_errorBound
#print axioms Optimlib.IsFiniteUnionOfPolyhedra.exists_fixedPointErrorBound
#print axioms Optimlib.IsAveraged.exists_infDist_linearRate_of_polyhedralGraph
#print axioms Optimlib.IsAveraged.exists_linearRate_of_polyhedralGraph
#print axioms Optimlib.Examples.AveragedRate.identity_rate
#print axioms Optimlib.Examples.AveragedRate.not_arbitrary_fixed_point
#print axioms Optimlib.Examples.AveragedRate.projection_one_step
#print axioms Optimlib.Examples.AveragedRate.product_error_bound
#print axioms Optimlib.Examples.AveragedRate.shrink
#print axioms Optimlib.Examples.AveragedRate.shrink_averaged
#print axioms Optimlib.Examples.AveragedRate.shrink_graph
#print axioms Optimlib.Examples.AveragedRate.shrink_fixed
#print axioms Optimlib.Examples.AveragedRate.shrink_eventually
#print axioms Optimlib.Examples.AveragedRate.shrink_rate
#print axioms Optimlib.Examples.AveragedRate.shrink_lcp_residual
#print axioms Optimlib.Examples.AveragedRate.no_global_bound
