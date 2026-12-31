import Optimlib

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ADMMErrorBound

abbrev Pair := WithLp 2 (ℝ × ℝ)

noncomputable def problem : ADMMProblem Pair ℝ ℝ where
  f _ := 0
  g z := ↑(z ^ 2 : ℝ)
  A := (WithLp.fstL 2 ℝ ℝ ℝ).toLinearMap
  B := LinearMap.id
  b := 1
  ρ := 1
  ρ_pos := one_pos
  proper_f := isProperFunction_zero Pair
  proper_g := isProperFunction_coe _
  closed_f := lowerSemicontinuous_const
  closed_g := (EReal.continuous_coe_iff.mpr (by fun_prop)).lowerSemicontinuous
  convex_f := convex_realEpigraph_zero Pair
  convex_g := by
    have hc := (convexOn_univ_norm (E := ℝ)).pow (fun _ _ => norm_nonneg _) 2
    simpa [realEpigraph, Real.norm_eq_abs, sq_abs, -EReal.coe_pow] using hc.convex_epigraph

theorem plq_f : IsPiecewiseLinearQuadratic problem.f := by
  refine IsPolyhedralFunction.isPiecewiseLinearQuadratic ?_ problem.proper_f
  unfold IsPolyhedralFunction
  convert IsPolyhedralSet.halfSpace (-ContinuousLinearMap.snd ℝ Pair ℝ) 0 using 1
  ext ⟨x, t⟩
  simp [mem_realEpigraph, problem]

theorem plq_g : IsPiecewiseLinearQuadratic problem.g := by
  let Q : PLQPiece problem.g := {
    cell := Set.univ
    polyhedral := by simpa using IsPolyhedralSet.halfSpace (0 : ℝ →L[ℝ] ℝ) 0
    A := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    b := 0
    c := 0
    symmetric := by intros; simp; ring
    formula := by
      intro x _
      simp only [problem, quadraticObjective, Real.inner_apply]
      congr 1
      change x ^ 2 = 1 / 2 * (2 * x * x) - 0 * x + 0
      ring }
  refine ⟨problem.proper_g, problem.convex_g, Unit, inferInstance, fun _ => Q, ?_⟩
  rw [Set.iUnion_const]
  simp [problem, Q, effectiveDomain, -EReal.coe_pow]

theorem no_linearRateData {μ α : ℝ} {L : NNReal} : ¬ problem.LinearRateData μ L α := by
  intro h
  have h0 : 0 ∈ convexSubdiff problem.f 0 :=
    (zero_mem_convexSubdiff_iff problem.proper_f _).mpr (isMinOn_univ_iff.mpr fun _ => le_rfl)
  have ht := h.strong.quadratic_support problem.proper_f h0
    (y := WithLp.toLp 2 (1, (0 : ℝ))) EReal.zero_ne_top
  simp [problem, WithLp.norm_toLp_fst] at ht
  linarith only [h.μ_pos, ht]

noncomputable def saddle (a : ℝ) : ADMMState Pair ℝ ℝ := ⟨WithLp.toLp 2 (1, a), 0, 0⟩

theorem saddle_family (a : ℝ) : problem.IsSaddle (saddle a) := by
  refine ⟨EReal.zero_ne_top, EReal.coe_ne_top _, ?_, fun s _ _ => ?_⟩
  · simp [saddle, ADMMProblem.residual, problem]
  simp [saddle, ADMMProblem.value, problem, -EReal.coe_pow]
  positivity

noncomputable def iter (k : ℕ) : ADMMState Pair ℝ ℝ :=
  let z := (1 / 3 : ℝ) ^ k
  ⟨WithLp.toLp 2 (1 + 3 * z, (-1) ^ k), z, -2 * z⟩

theorem orbit : problem.IsOrbit iter := by
  intro k
  constructor
  · refine isMinOn_univ_iff.mpr fun x => ?_
    simp only [iter, problem, admmBlockObjective, Real.inner_apply, Real.norm_eq_abs, sq_abs,
      pow_succ (1 / 3 : ℝ) k, zero_add, EReal.coe_le_coe_iff, ContinuousLinearMap.coe_coe,
      WithLp.fstL_apply, WithLp.toLp_fst, LinearMap.id_apply]
    linarith only [sq_nonneg (x.fst - (1 + (1 / 3 : ℝ) ^ k))]
  · refine isMinOn_univ_iff.mpr fun z => ?_
    simp only [iter, problem, admmBlockObjective, Real.inner_apply, Real.norm_eq_abs, sq_abs,
      pow_succ (1 / 3 : ℝ) k, ← EReal.coe_add, EReal.coe_le_coe_iff, ContinuousLinearMap.coe_coe,
      WithLp.fstL_apply, WithLp.toLp_fst, LinearMap.id_apply]
    linarith only [sq_nonneg (z - (1 / 3 : ℝ) ^ k / 3)]
  · simp [iter, problem, ADMMProblem.residual, pow_succ]
    ring

theorem first_residuals :
    ADMMState.triple ⟨WithLp.toLp 2 (-2 / 3, (0 : ℝ)), 0, 4 / 3⟩ ∈
      problem.saddleResidual (iter 1).triple := by
  have hr : problem.residual (iter 1) = 4 / 3 := by
    norm_num [iter, ADMMProblem.residual, problem]
  have hd : problem.dualResidual (iter 0) (iter 1) = WithLp.toLp 2 (-2 / 3, (0 : ℝ)) := by
    apply ext_inner_right ℝ
    intro z
    rw [ADMMProblem.dualResidual, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
      WithLp.prod_inner_apply]
    norm_num [problem, iter, Real.inner_apply]
  rw [← hr, ← hd]
  exact (orbit 0).mem_saddleResidual

theorem geometric : ∃ (w : ℝ) (M q H : ℝ) (N : ℕ), problem.GeometricRate iter w M q H N :=
  orbit.geometric_rate_of_plq (saddle_family 0) plq_f plq_g

theorem distance_to_set_not_point :
    Tendsto (fun k => problem.saddleDist (iter k)) atTop (𝓝 0) ∧
      ∀ k, 1 ≤ dist (iter k).triple (saddle 0).triple := by
  obtain ⟨w, M, q, H, N, h⟩ := geometric
  constructor
  · rw [← tendsto_add_atTop_iff_nat 2]
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one h.q_pos.le h.q_lt_one
    have hle := (eventually_ge_atTop N).mono h.saddleDist_le
    refine squeeze_zero' (.of_forall fun _ => Metric.infDist_nonneg) hle ?_
    simpa only [mul_zero] using (ht.const_mul M).const_mul H
  · intro k
    rw [dist_eq_norm]
    refine le_trans ?_ (WithLp.norm_fst_le Pair ((iter k).triple - (saddle 0).triple))
    refine le_trans ?_ (WithLp.norm_snd_le ℝ ((iter k).x - (saddle 0).x))
    simp [iter, saddle]

theorem oscillating_primal : ¬ ∃ x, Tendsto (fun k => (iter k).x) atTop (𝓝 x) := by
  rintro ⟨x, hx⟩
  have hy : Tendsto (fun k : ℕ => (-1 : ℝ) ^ k) atTop (𝓝 x.snd) :=
    ((WithLp.sndL 2 ℝ ℝ ℝ).continuous.tendsto x).comp hx
  have hφ : StrictMono fun k : ℕ => 2 * k := fun _ _ h => Nat.mul_lt_mul_of_pos_left h (by decide)
  have he : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k)) atTop (𝓝 x.snd) :=
    hy.comp hφ.tendsto_atTop
  have ho : Tendsto (fun k : ℕ => (-1 : ℝ) ^ (2 * k + 1)) atTop (𝓝 x.snd) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hy).comp hφ.tendsto_atTop
  simp [pow_succ, pow_mul] at he ho
  linarith only [he, ho]

end Optimlib.Examples.ADMMErrorBound

#print axioms Optimlib.ADMMTriple
#print axioms Optimlib.ADMMState.triple
#print axioms Optimlib.ADMMProblem.saddleSet
#print axioms Optimlib.ADMMProblem.saddleDist
#print axioms Optimlib.ADMMProblem.saddleResidual
#print axioms Optimlib.ADMMProblem.saddleSet_eq_zeros
#print axioms Optimlib.ADMMProblem.saddleResidual_graph
#print axioms Optimlib.ADMMProblem.Step.mem_saddleResidual
#print axioms Optimlib.ADMMProblem.exists_saddleResidual_errorBound
#print axioms Optimlib.ADMMProblem.exists_step_errorBound
#print axioms Optimlib.ADMMProblem.IsSaddle.isAveraged_dualDR
#print axioms Optimlib.ADMMProblem.Step.dual_image_bounds
#print axioms Optimlib.ADMMProblem.Step.residuals_le_increment
#print axioms Optimlib.ADMMProblem.IsSaddle.infDist_dualPoint_le
#print axioms Optimlib.ADMMProblem.IsOrbit.eventually_dual_errorBound
#print axioms Optimlib.ADMMProblem.dualBImage
#print axioms Optimlib.ADMMProblem.GeometricRate
#print axioms Optimlib.ADMMProblem.GeometricRate.infDist_le
#print axioms Optimlib.ADMMProblem.IsOrbit.geometric_rate_of_polyhedral_graph
#print axioms Optimlib.ADMMProblem.IsOrbit.geometric_rate_of_plq
#print axioms Optimlib.Examples.ADMMErrorBound.Pair
#print axioms Optimlib.Examples.ADMMErrorBound.problem
#print axioms Optimlib.Examples.ADMMErrorBound.plq_f
#print axioms Optimlib.Examples.ADMMErrorBound.plq_g
#print axioms Optimlib.Examples.ADMMErrorBound.no_linearRateData
#print axioms Optimlib.Examples.ADMMErrorBound.saddle
#print axioms Optimlib.Examples.ADMMErrorBound.saddle_family
#print axioms Optimlib.Examples.ADMMErrorBound.iter
#print axioms Optimlib.Examples.ADMMErrorBound.orbit
#print axioms Optimlib.Examples.ADMMErrorBound.first_residuals
#print axioms Optimlib.Examples.ADMMErrorBound.geometric
#print axioms Optimlib.Examples.ADMMErrorBound.distance_to_set_not_point
#print axioms Optimlib.Examples.ADMMErrorBound.oscillating_primal
