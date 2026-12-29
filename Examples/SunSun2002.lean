/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Semismooth Newton for a trace-constrained SDP

This example applies the PSD projection results of Sun and Sun, *Semismooth
Matrix-Valued Functions* (2002). Minimize `tr(CX)` over `X ⪰ 0`, `tr X = 1`.
For `C = diag(1,2)` a mixed spectral coefficient controls the off-diagonal
Newton direction. For `C = I`, a segment of optimal roots prevents isolation.
The SDP and the comparison are our applications of the projection results.
-/

set_option autoImplicit false

noncomputable section

open Filter Metric Topology

namespace Optimlib.Examples.SunSun2002

open SymmetricMatrix

local notation "S" => SymmetricMatrix (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "A" => traceCLM (Fin 2)
local notation "J" => clarkeJacobian (coneProjection K)

/-- The diagonal cost with a simple least eigenvalue. -/
def cost : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 2])

/-- The first coordinate projector, the proposed primal solution. -/
def x₁ : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0])

/-- The second coordinate projector, also the slack for multiplier `1`. -/
def x₂ : S := ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1])

/-- Both the right-hand side and the projection step are one. -/
def residual (c : S) := coneKKTResidual K A 1 (fun _ => c) 1

/-- Use every Clarke selection of the projection at the current KKT input. -/
def family (c : S) := coneKKTFamily J A (fun _ => c) 1

/-- The first projector is PSD with trace one. -/
theorem first_feasible : x₁ ∈ conicFeasible K A 1 := by
  norm_num [mem_sdpFeasible_iff, x₁, Matrix.trace_fin_two, Matrix.posSemidef_diagonal_iff,
    Fin.forall_fin_two]

/-- The second projector satisfies the same primal constraints. -/
theorem second_feasible : x₂ ∈ conicFeasible K A 1 := by
  norm_num [mem_sdpFeasible_iff, x₂, Matrix.trace_fin_two, Matrix.posSemidef_diagonal_iff,
    Fin.forall_fin_two]

/-- With the sign convention `C - A* y`, the slack is the second projector. -/
theorem slack : cost - (A).adjoint 1 = x₂ := by
  apply SymmetricMatrix.ext
  simp only [cost, x₂, adjoint_traceCLM_apply, one_smul, toMatrix_sub, toMatrix_one,
    toMatrix_ofMatrix]
  rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.diagonal_eq_diagonal_iff]
  norm_num [Fin.forall_fin_two]

/-- The product of the two complementary projectors is zero. -/
theorem root : residual cost (x₁, 1) = 0 := by
  rw [residual, sdpKKTResidual_eq_zero_iff one_pos, mem_sdpDualFeasible_iff, slack]
  refine ⟨first_feasible, second_feasible.2, ?_⟩
  rw [x₁, x₂, toMatrix_ofMatrix, toMatrix_ofMatrix, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_zero, Matrix.diagonal_eq_diagonal_iff]
  norm_num [Fin.forall_fin_two]

/-- The dual maximizes `y`, represented by minimizing `-y`. Both values are attained. -/
theorem optimal_values :
    let f := fun X : S => (cost.toMatrix * X.toMatrix).trace
    x₁ ∈ minimizers f (conicFeasible K A 1) ∧
    (1 : ℝ) ∈ minimizers (fun y => -y) (conicDualFeasible K A cost) ∧
    optimalValue f (conicFeasible K A 1) = 1 ∧
    -optimalValue (fun y => -y) (conicDualFeasible K A cost) = 1 := by
  intro f
  obtain ⟨hp, hd⟩ := sdp_optimal_of_coneKKTResidual_eq_zero one_pos root
  simp only [Real.inner_apply, one_mul] at hd
  refine ⟨hp, hd, ?_, ?_⟩
  · rw [(mem_minimizers_iff_optimalValue.mp hp).2]
    norm_num [cost, x₁, Matrix.diagonal_mul_diagonal, Matrix.trace_fin_two]
  · rw [(mem_minimizers_iff_optimalValue.mp hd).2, EReal.coe_neg, EReal.coe_one, neg_neg]

local notation "Z" => coneKKTInput A (fun _ => cost) 1 (x₁, 1)

/-- The projection input is indefinite even though the primal matrix is PSD. -/
theorem projection_input : (Z).toMatrix = Matrix.diagonal ![1, -1] := by
  simp only [coneKKTInput, slack, one_smul, toMatrix_sub, x₁, x₂, toMatrix_ofMatrix]
  rw [Matrix.diagonal_sub, Matrix.diagonal_eq_diagonal_iff]
  norm_num [Fin.forall_fin_two]

/-- Every Clarke selection preserves the positive block, kills the negative
block and halves the two mixed entries. -/
theorem projection_action {V : S →L[ℝ] S} (hV : V ∈ J Z) (H : S) :
    (V H).toMatrix = !![H.toMatrix 0 0, H.toMatrix 0 1 / 2; H.toMatrix 1 0 / 2, 0] := by
  have hU : (inFrame 1 Z).toMatrix = Matrix.diagonal ![1, -1] := by
    rw [inFrame_one, projection_input]
  ext i j
  have hn : ![(1 : ℝ), -1] i ≠ 0 := by fin_cases i <;> norm_num
  have h := inFrame_clarkeJacobian_psdProjection hU hV H i j (Or.inl hn)
  rw [inFrame_one, inFrame_one] at h
  rw [h]
  fin_cases i <;> fin_cases j <;> norm_num [absDD, Real.sign] <;> ring

/-- The first diagonal equation determines the multiplier. The trace equation
recovers the missing first diagonal entry of `H`. -/
theorem kkt_action {V : S →L[ℝ] S} (hV : V ∈ J Z) (H : S) (y : ℝ) :
    let d := coneKKTMatrix A 0 1 V (H, y)
    d.1.toMatrix = !![-y, H.toMatrix 0 1 / 2; H.toMatrix 1 0 / 2, H.toMatrix 1 1] ∧
    d.2 = H.toMatrix 0 0 + H.toMatrix 1 1 := by
  simp only [coneKKTMatrix_apply, adjoint_traceCLM_apply, one_smul, traceCLM_apply,
    Matrix.trace_fin_two, and_true, toMatrix_sub, projection_action hV]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- A nonzero pure off-diagonal direction tests both the right derivative and
all the Newton matrices, not just the diagonal restriction of the SDP. -/
theorem off_diagonal :
    ∃ H : S, H.toMatrix = !![0, 1; 1, 0] ∧
      HasRightDerivative (coneProjection K) Z H ((1 / 2 : ℝ) • H) ∧
      ∀ V ∈ J Z, coneKKTMatrix A 0 1 V (H, 0) = ((1 / 2 : ℝ) • H, 0) := by
  let H : S := ofMatrix !![0, 1; 1, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hH : H.toMatrix = !![0, 1; 1, 0] := rfl
  refine ⟨H, hH, ?_, ?_⟩
  · have hd := hasRightDerivative_psdProjection Z H
    obtain ⟨V, hV, hv⟩ := hd.exists_mem_clarkeJacobian
      (stronglySemismoothAt_psdProjection Z).lipschitz
    have he : V H = (1 / 2 : ℝ) • H := by
      apply SymmetricMatrix.ext
      rw [projection_action hV]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hH]
    rwa [← he, hv]
  · intro V hV
    obtain ⟨h, ht⟩ := kkt_action hV H 0
    refine Prod.ext (SymmetricMatrix.ext ?_) ?_
    · rw [h]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [hH]
    · rw [ht, hH]
      norm_num

/-- The mixed coefficient leaves no nonzero off-diagonal kernel direction. -/
theorem kkt_kernel_trivial {V : S →L[ℝ] S} (hV : V ∈ J Z) :
    LinearMap.ker (coneKKTMatrix A 0 1 V).toLinearMap = ⊥ := by
  rw [LinearMap.ker_eq_bot, injective_iff_map_eq_zero]
  rintro ⟨H, y⟩ h
  change coneKKTMatrix A 0 1 V (H, y) = 0 at h
  have hd := kkt_action hV H y
  simp [h, ← Matrix.ext_iff, Fin.forall_fin_two] at hd
  refine Prod.ext (SymmetricMatrix.ext ?_) ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  · change y = 0
    linarith

/-- The Newton matrices act on a finite-dimensional space of equal input and output size. -/
theorem kkt_regular {V : S →L[ℝ] S} (hV : V ∈ J Z) :
    (coneKKTMatrix A 0 1 V).IsInvertible := by
  have hk := kkt_kernel_trivial hV
  exact ⟨ContinuousLinearEquiv.ofBijective _ hk (LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))), rfl⟩

/-- The regularity test applies to the full family, with no choice rule. -/
theorem newton_quadratic_ball :
    ∃ r C, SemismoothNewtonQuadraticBall (residual cost) (family cost) (x₁, 1) r C := by
  have hP := stronglySemismoothAt_psdProjection Z
  exact linearConeKKT_newton_local_quadratic root hP hP.lipschitz.clarkeJacobian_family
    (fun _ => Set.Subset.rfl) (fun _ hV => kkt_regular hV)

/-- Every sufficiently close start has an orbit. Every such orbit tends to the
optimal pair with a common quadratic error bound at every step. -/
theorem newton_converges_quadratically :
    ∃ r > 0, ∃ C : ℝ, 0 < C ∧
      (∀ z ∈ closedBall (x₁, (1 : ℝ)) r, ∃ u M, u 0 = z ∧
        IsSemismoothNewtonOrbit (residual cost) (family cost) u M) ∧
      ∀ u M, IsSemismoothNewtonOrbit (residual cost) (family cost) u M →
        u 0 ∈ closedBall (x₁, 1) r → Tendsto u atTop (𝓝 (x₁, 1)) ∧
        ∀ k, dist (u (k + 1)) (x₁, 1) ≤ C * dist (u k) (x₁, 1) ^ 2 := by
  obtain ⟨r, C, h⟩ := newton_quadratic_ball
  exact ⟨r, h.radius_pos, C, h.C_pos, fun _ hz => h.exists_orbit hz,
    fun _ _ hu h₀ => ⟨h.tendsto hu h₀, h.dist_succ_le_sq hu h₀⟩⟩

/-! ## Failure of isolation for the identity cost -/

/-- The slack now vanishes. Every point on the segment gives a root with the
same multiplier and minimizes the trace. -/
theorem identity_segment {X : S} (hX : X ∈ segment ℝ x₁ x₂) :
    residual 1 (X, 1) = 0 ∧
      X ∈ minimizers (fun Y : S => Y.toMatrix.trace) (conicFeasible K A 1) := by
  have hc : Convex ℝ (conicFeasible K A 1) :=
    ((convex_singleton (1 : ℝ)).linear_preimage (A).toLinearMap).inter (K).convex
  have hr : residual 1 (X, 1) = 0 := by
    rw [residual, sdpKKTResidual_eq_zero_iff one_pos, mem_sdpDualFeasible_iff,
      adjoint_traceCLM_apply, one_smul, sub_self, toMatrix_zero, Matrix.mul_zero]
    exact ⟨hc.segment_subset first_feasible second_feasible hX, Matrix.PosSemidef.zero, rfl⟩
  refine ⟨hr, ?_⟩
  simpa only [toMatrix_one, Matrix.one_mul] using
    (sdp_optimal_of_coneKKTResidual_eq_zero one_pos hr).1

/-- The segment has distinct optimal endpoints. -/
theorem identity_two_solutions :
    x₁ ≠ x₂ ∧ x₁ ∈ minimizers (fun X : S => X.toMatrix.trace) (conicFeasible K A 1) ∧
      x₂ ∈ minimizers (fun X : S => X.toMatrix.trace) (conicFeasible K A 1) := by
  refine ⟨?_, (identity_segment (left_mem_segment ..)).2,
    (identity_segment (right_mem_segment ..)).2⟩
  intro he
  have h := congrArg (fun X : S => X.toMatrix 0 0) he
  norm_num [x₁, x₂] at h

/-- Even arbitrarily small balls about the first optimal pair contain other roots. -/
theorem identity_nonisolated {r : ℝ} (hr : 0 < r) :
    ∃ z ∈ ball (x₁, (1 : ℝ)) r, z ≠ (x₁, 1) ∧ residual 1 z = 0 := by
  obtain ⟨X, hX, hd⟩ := Metric.mem_closure_iff.mp
    (segment_subset_closure_openSegment (left_mem_segment ℝ x₁ x₂)) r hr
  refine ⟨(X, 1), ?_, ?_, (identity_segment (openSegment_subset_segment ℝ x₁ x₂ hX)).1⟩
  · rw [mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_comm X x₁).trans_lt hd, by simpa using hr⟩
  · intro he
    have he' : X = x₁ := congrArg Prod.fst he
    exact identity_two_solutions.1 (left_mem_openSegment_iff.mp (he' ▸ hX))

/-- Optimality cannot replace regularity: some Clarke choice gives a singular
KKT matrix. Otherwise a stationary step at a nearby root would halve its distance. -/
theorem identity_singular :
    ∃ V ∈ J (coneKKTInput A (fun _ => 1) 1 (x₁, 1)), ¬(coneKKTMatrix A 0 1 V).IsInvertible := by
  by_contra! hi
  have hP := stronglySemismoothAt_psdProjection (coneKKTInput A (fun _ => 1) 1 (x₁, 1))
  have hroot := (identity_segment (left_mem_segment ℝ x₁ x₂)).1
  obtain ⟨r, C, h⟩ := linearConeKKT_newton_local_quadratic hroot hP
    hP.lipschitz.clarkeJacobian_family (fun _ => Set.Subset.rfl) hi
  obtain ⟨z, hz, hne, hzero⟩ := identity_nonisolated h.radius_pos
  have hm := ball_subset_closedBall hz
  obtain ⟨M, hM⟩ := h.nonempty hm
  unfold residual at hzero
  have hd := h.dist_le_half hm hM (y := z) (by rw [sub_self, map_zero, hzero, neg_zero])
  linarith [dist_pos.mpr hne]

end Optimlib.Examples.SunSun2002

#print axioms Optimlib.Examples.SunSun2002.cost
#print axioms Optimlib.Examples.SunSun2002.x₁
#print axioms Optimlib.Examples.SunSun2002.x₂
#print axioms Optimlib.Examples.SunSun2002.residual
#print axioms Optimlib.Examples.SunSun2002.family
#print axioms Optimlib.Examples.SunSun2002.first_feasible
#print axioms Optimlib.Examples.SunSun2002.second_feasible
#print axioms Optimlib.Examples.SunSun2002.slack
#print axioms Optimlib.Examples.SunSun2002.root
#print axioms Optimlib.Examples.SunSun2002.optimal_values
#print axioms Optimlib.Examples.SunSun2002.projection_input
#print axioms Optimlib.Examples.SunSun2002.projection_action
#print axioms Optimlib.Examples.SunSun2002.kkt_action
#print axioms Optimlib.Examples.SunSun2002.off_diagonal
#print axioms Optimlib.Examples.SunSun2002.kkt_kernel_trivial
#print axioms Optimlib.Examples.SunSun2002.kkt_regular
#print axioms Optimlib.Examples.SunSun2002.newton_quadratic_ball
#print axioms Optimlib.Examples.SunSun2002.newton_converges_quadratically
#print axioms Optimlib.Examples.SunSun2002.identity_segment
#print axioms Optimlib.Examples.SunSun2002.identity_two_solutions
#print axioms Optimlib.Examples.SunSun2002.identity_nonisolated
#print axioms Optimlib.Examples.SunSun2002.identity_singular
