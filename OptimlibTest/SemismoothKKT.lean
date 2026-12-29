/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.SemismoothKKT

/-! ## The half-plane `x₁ ≥ 0` with one equality and gradient `x ↦ x` -/

local notation "X" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)
local notation "A" => WithLp.sndL 2 ℝ ℝ ℝ
local notation "B" => WithLp.fstL 2 ℝ ℝ ℝ
local notation "K" => ProperCone.comap B (ProperCone.nonneg ℝ ℝ)
local notation "P" => coneProjection K
local notation "Iₓ" => ContinuousLinearMap.id ℝ X
local notation "D" => ContinuousLinearMap.comp (ContinuousLinearMap.adjoint A) A
local notation "τ" => (1 / 2 : ℝ)

theorem adjoint_snd (v : ℝ) : (A).adjoint v = vec (0, v) := by
  apply ext_inner_left ℝ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [WithLp.prod_inner_apply]

theorem projection (x : X) : P x = vec (max x.fst 0, x.snd) := by
  refine (coneProjection_eq_iff_inner_le_zero K _ _).mpr ⟨?_, ?_⟩
  · change 0 ≤ max x.fst 0
    exact le_max_right _ _
  intro y hy
  change 0 ≤ y.fst at hy
  rw [WithLp.prod_inner_apply, Real.inner_apply, Real.inner_apply]
  change (x.fst - max x.fst 0) * (y.fst - max x.fst 0) + (x.snd - x.snd) * (y.snd - x.snd) ≤ 0
  rcases le_total 0 x.fst with h | h
  · simp [max_eq_left h]
  · simpa [max_eq_right h] using mul_nonpos_of_nonpos_of_nonneg h hy

theorem projection_smul (x : X) {t : ℝ} (ht : 0 ≤ t) : P (t • x) = t • P x := by
  rw [projection, projection]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ rfl)
  change max (t * x.fst) 0 = t * max x.fst 0
  rw [mul_max_of_nonneg _ _ ht, mul_zero]

/-- At the origin homogeneity makes the radial remainder vanish exactly. -/
theorem projection_strong : StronglySemismoothAt P 0 := by
  have hz : P 0 = 0 := by simpa using projection_smul 0 (le_refl (0 : ℝ))
  refine StronglySemismoothAt.of_fderiv
    (locallyLipschitzAt_of_lipschitzWith (lipschitzWith_coneProjection K) _) ?_
    ⟨1, zero_lt_one, .of_forall fun x hx => ?_⟩
  · intro d
    refine ⟨P d, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h : 0 < t := ht
    rw [zero_add, hz, sub_zero, projection_smul d h.le, inv_smul_smul₀ h.ne']
  · have hr : HasRightDerivative P x x (P x) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have h : 0 < t := ht
      rw [show x + t • x = (1 + t) • x by rw [add_smul, one_smul],
        projection_smul x (by positivity), add_smul, one_smul, add_sub_cancel_left,
        inv_smul_smul₀ h.ne']
    have he := tendsto_nhds_unique (hasRightDerivative_fderiv hx x) hr
    simp [hz, he]

/-- Every Clarke matrix preserves the equality row `x₂`, including at the kink. -/
theorem clarke_snd {V : X →L[ℝ] X} (hv : V ∈ clarkeJacobian P 0) : (A).comp V = A := by
  let L := ContinuousLinearMap.compL ℝ X X ℝ A
  have he : (A) ∘ P = (A) := by funext x; rw [Function.comp_apply, projection]; rfl
  have hs : clarkeJacobian P 0 ⊆ L ⁻¹' {A} := by
    apply clarkeJacobian_subset_of_eventually (isClosed_singleton.preimage L.continuous)
      ((convex_singleton A).linear_preimage L.toLinearMap)
    refine .of_forall fun x hx => ?_
    have hd := (A).hasFDerivAt.comp x hx.hasFDerivAt
    rw [he] at hd
    exact hd.unique (A).hasFDerivAt
  exact hs hv

/-- With `x₂ = 0`, the second block row fixes `u₂`; the first then fixes the
multiplier. The factor `1/2` excludes any remaining primal kernel. -/
theorem clarke_regular (V : X →L[ℝ] X) (hv : V ∈ clarkeJacobian P 0) :
    (coneKKTMatrix A Iₓ τ V).IsInvertible := by
  have hi : Function.Injective (coneKKTMatrix A Iₓ τ V).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h
    change coneKKTMatrix A Iₓ τ V (u, v) = 0 at h
    rw [coneKKTMatrix_apply, Prod.mk_eq_zero, sub_eq_zero] at h
    obtain ⟨hu, ha⟩ := h
    change u = V (u - τ • (u - (A).adjoint v)) at hu
    have hv0 : v = 0 := by
      have he := congrArg (A) hu
      rw [← ContinuousLinearMap.comp_apply, clarke_snd hv, map_sub, map_smul, map_sub,
        ha, adjoint_snd] at he
      change (0 : ℝ) = 0 - τ * (0 - v) at he
      linarith
    rw [hv0, map_zero, sub_zero, show u - τ • u = τ • u by module] at hu
    have hV : ‖V‖ ≤ 1 := clarkeJacobian_norm_le (lipschitzWith_coneProjection K).lipschitzOnWith
      univ_mem hv
    have hn := V.le_of_opNorm_le hV (τ • u)
    rw [← hu, norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ τ)] at hn
    exact Prod.ext (norm_eq_zero.mp (by linarith [norm_nonneg u] : ‖u‖ = 0)) hv0
  exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

/-- The same root is regular for both families, with no chain rule assumption. -/
theorem boundary_rates :
    StronglySemismoothAt (coneKKTResidual K A 0 id τ) 0 ∧
    (∃ r, SemismoothNewtonBall (coneKKTResidual K A 0 id τ)
      (coneKKTFamily (bJacobian P) A id τ) 0 r) ∧
    ∃ r C, SemismoothNewtonQuadraticBall (coneKKTResidual K A 0 id τ)
      (coneKKTFamily (clarkeJacobian P) A id τ) 0 r C := by
  have hp : coneKKTResidual K A 0 id τ 0 = 0 := by
    rw [coneKKTResidual_eq_zero_iff (by norm_num : 0 < τ)]
    simp [conicFeasible, conicDualFeasible]
  have hP : StronglySemismoothAt P (coneKKTInput A id τ 0) := by
    simpa [coneKKTInput] using projection_strong
  have hl : LocallyLipschitzAt (fderiv ℝ (id : X → X)) 0 := by
    rw [show fderiv ℝ (id : X → X) = fun _ => Iₓ from funext fun x => (hasFDerivAt_id x).fderiv]
    exact locallyLipschitzAt_of_lipschitzWith (LipschitzWith.const _) _
  have hi : ∀ V ∈ clarkeJacobian P (coneKKTInput A id τ 0),
      (coneKKTMatrix A (fderiv ℝ id (0 : X)) τ V).IsInvertible := by
    rw [(hasFDerivAt_id (0 : X)).fderiv]
    simpa [coneKKTInput] using clarke_regular
  exact ⟨hP.coneKKTResidual contDiffAt_id hl 0,
    coneKKT_newton_local hp hP.semismoothAt contDiffAt_id hP.lipschitz.bJacobian_family
      (bJacobian_subset_clarkeJacobian P)
      (fun V hv => hi V (bJacobian_subset_clarkeJacobian P _ hv)),
    coneKKT_newton_local_quadratic hp hP contDiffAt_id hl hP.lipschitz.clarkeJacobian_family
      (fun _ => Subset.rfl) hi⟩

/-- Both one-sided projection matrices occur at zero. -/
theorem two_branches : Iₓ ∈ bJacobian P 0 ∧ D ∈ bJacobian P 0 := by
  let a := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ha (n) : 0 < a n := by unfold a; positivity
  have ht : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Tendsto (fun n => a n • vec (1, 0)) atTop (𝓝 0) := by
    simpa using ht.smul_const (vec (1, 0))
  have hv : Tendsto (fun n => -a n • vec (1, 0)) atTop (𝓝 0) := by
    simpa using ht.neg.smul_const (vec (1, 0))
  constructor
  · refine mem_bJacobian_of_tendsto hu tendsto_const_nhds (.of_forall fun n =>
      mem_bJacobian_of_hasFDerivAt ((Iₓ).hasFDerivAt.congr_of_eventuallyEq ?_))
    have hp : 0 < B (a n • vec (1, 0)) := by simpa using ha n
    filter_upwards [(B).continuous.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hp)] with x hx
    rw [projection, max_eq_left (show 0 < x.fst from hx).le]
    rfl
  · refine mem_bJacobian_of_tendsto hv tendsto_const_nhds (.of_forall fun n =>
      mem_bJacobian_of_hasFDerivAt ((D).hasFDerivAt.congr_of_eventuallyEq ?_))
    have hn : B (-a n • vec (1, 0)) < 0 := by simpa using neg_neg_of_pos (ha n)
    filter_upwards [(B).continuous.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)] with x hx
    rw [projection, max_eq_right (show x.fst < 0 from hx).le,
      ContinuousLinearMap.comp_apply, adjoint_snd]
    rfl

/-- The two selected block matrices act differently on the first primal axis. -/
theorem distinct_blocks :
    let J := coneKKTFamily (bJacobian P) A id τ 0
    let d : X × ℝ := (vec (1, 0), 0)
    ∃ U ∈ J, ∃ V ∈ J, U d = τ • d ∧ V d = d ∧ U d ≠ V d := by
  intro J d
  have hj : J = coneKKTMatrix A Iₓ τ '' bJacobian P 0 := by
    unfold J
    rw [coneKKTFamily_eq differentiableAt_id, (hasFDerivAt_id _).fderiv]
    simp [coneKKTInput]
  rw [hj]
  refine ⟨_, ⟨Iₓ, two_branches.1, rfl⟩, _, ⟨D, two_branches.2, rfl⟩, ?_, ?_, ?_⟩ <;>
    norm_num [d, adjoint_snd, Prod.ext_iff, WithLp.ext_iff]

/-- Changing only the equality to `x₁ = 0` makes the second branch singular:
a pure multiplier direction vanishes. -/
theorem singular_boundary :
    coneKKTResidual K B 0 id τ 0 = 0 ∧
    ∃ V ∈ coneKKTFamily (bJacobian P) B id τ 0, ¬ V.IsInvertible := by
  constructor
  · rw [coneKKTResidual_eq_zero_iff (by norm_num : 0 < τ)]
    simp [conicFeasible, conicDualFeasible]
  rw [coneKKTFamily_eq differentiableAt_id, (hasFDerivAt_id _).fderiv]
  refine ⟨_, ⟨D, by simpa [coneKKTInput] using two_branches.2, rfl⟩, fun hi => ?_⟩
  have he : (B).adjoint 1 = vec (1, 0) := by
    apply ext_inner_left ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]
    simp [WithLp.prod_inner_apply]
  have hz : coneKKTMatrix B Iₓ τ D (0, 1) = 0 := by simp [he, adjoint_snd]
  exact one_ne_zero (congrArg Prod.snd (hi.injective (hz.trans (map_zero _).symm)))

/-! ## The sign, step and optimality conditions are independent of the rate. -/

theorem zero_step_loses_duality :
    let R := ProperCone.nonneg ℝ ℝ
    let I := ContinuousLinearMap.id ℝ ℝ
    coneKKTResidual R I 1 id 0 (1, 2) = 0 ∧ (2 : ℝ) ∉ conicDualFeasible R I 1 := by
  intro R I
  have he : coneProjection R 1 = 1 := (coneProjection_eq_iff_inner_le_zero R 1 1).mpr
    ⟨by simp [R, ProperCone.mem_nonneg], by simp⟩
  refine ⟨by simp [coneKKTResidual, naturalResidual_cone, he, I], fun h => ?_⟩
  have hn := ProperCone.mem_innerDual.mp h (x := 1)
    (show (1 : ℝ) ∈ R by simp [R, ProperCone.mem_nonneg])
  norm_num [I, Real.inner_apply] at hn

/-- The root of the concave objective `-x²` at the endpoint is not a minimizer. -/
theorem nonconvex_root :
    let R := ProperCone.nonneg ℝ ℝ
    let f := fun x : ℝ => -(x ^ 2)
    coneKKTResidual R (0 : ℝ →L[ℝ] ℝ) 0 (gradient f) 1 0 = 0 ∧
      (0 : ℝ) ∉ minimizers f (conicFeasible R (0 : ℝ →L[ℝ] ℝ) 0) := by
  intro R f
  have hg : gradient f 0 = 0 := by
    rw [gradient_eq_deriv', (hasDerivAt_pow 2 (0 : ℝ)).fun_neg.deriv]
    norm_num
  refine ⟨?_, fun h => ?_⟩
  · rw [coneKKTResidual_eq_zero_iff one_pos]
    simp [conicFeasible, conicDualFeasible, hg]
  · have hn := isMinOn_iff.mp h.2 1 ⟨by simp, by simp [R, ProperCone.mem_nonneg]⟩
    norm_num [f] at hn

open SymmetricMatrix

/-- Nonzero complementary rank-one matrices give both optima at a nonunit step. -/
theorem sdp_rank_one :
    let C := positiveSemidefiniteCone (Fin 2)
    let T := traceCLM (Fin 2)
    let x := ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 3])
    let s := ofMatrix _ (Matrix.isHermitian_diagonal ![(4 : ℝ), 0])
    let c := s + 1
    coneKKTResidual C T 3 (fun _ => c) 2 (x, 1) = 0 ∧
    x ∈ minimizers (fun z => (c.toMatrix * z.toMatrix).trace) (conicFeasible C T 3) ∧
    (1 : ℝ) ∈ minimizers (fun y => -(3 * y)) (conicDualFeasible C T c) := by
  intro C T x s c
  have hs : c - T.adjoint 1 = s := by simp [c, T]
  have hr : coneKKTResidual C T 3 (fun _ => c) 2 (x, 1) = 0 := by
    rw [sdpKKTResidual_eq_zero_iff (by norm_num : (0 : ℝ) < 2), mem_sdpFeasible_iff,
      mem_sdpDualFeasible_iff, hs]
    norm_num [T, x, s, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.posSemidef_diagonal_iff, Matrix.diagonal_mul_diagonal, Fin.forall_fin_two]
    funext i
    fin_cases i <;> norm_num
  exact ⟨hr, by simpa [Real.inner_apply, mul_comm] using
    sdp_optimal_of_coneKKTResidual_eq_zero (by norm_num : (0 : ℝ) < 2) hr⟩

/-- Reversing the slack keeps the matrix product zero but destroys the root. -/
theorem sdp_negative_slack :
    let C := positiveSemidefiniteCone (Fin 2)
    let T := traceCLM (Fin 2)
    let x := ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 3])
    let s := ofMatrix _ (Matrix.isHermitian_diagonal ![(-4 : ℝ), 0])
    let c := s + 1
    x ∈ conicFeasible C T 3 ∧ x.toMatrix * (c - T.adjoint 1).toMatrix = 0 ∧
      coneKKTResidual C T 3 (fun _ => c) 2 (x, 1) ≠ 0 := by
  intro C T x s c
  have hs : c - T.adjoint 1 = s := by simp [c, T]
  refine ⟨?_, ?_, fun hr => ?_⟩
  · norm_num [C, T, x, mem_sdpFeasible_iff, Matrix.trace_diagonal, Fin.sum_univ_two,
      Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  · rw [hs]
    norm_num [x, s, Matrix.diagonal_mul_diagonal]
    funext i
    fin_cases i <;> norm_num
  · have hy := (sdpKKTResidual_eq_zero_iff (by norm_num : (0 : ℝ) < 2) |>.mp hr).2.1
    rw [mem_sdpDualFeasible_iff, hs] at hy
    norm_num [s, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two] at hy

end Optimlib.Examples.SemismoothKKT

#print axioms Optimlib.coneKKTInput
#print axioms Optimlib.coneKKTResidual
#print axioms Optimlib.coneKKTResidual_eq_zero_iff
#print axioms Optimlib.coneKKTInputDeriv
#print axioms Optimlib.fderiv_coneKKTInput
#print axioms Optimlib.coneKKTMatrix
#print axioms Optimlib.coneKKTMatrix_apply
#print axioms Optimlib.coneKKTFamily
#print axioms Optimlib.coneKKTFamily_eq
#print axioms Optimlib.SemismoothAt.coneKKTResidual
#print axioms Optimlib.StronglySemismoothAt.coneKKTResidual
#print axioms Optimlib.coneKKT_newton_local
#print axioms Optimlib.coneKKT_newton_local_quadratic
#print axioms Optimlib.linearConeKKT_newton_local_quadratic
#print axioms Optimlib.sdpKKTResidual_eq_zero_iff
#print axioms Optimlib.sdp_optimal_of_coneKKTResidual_eq_zero
#print axioms Optimlib.Examples.SemismoothKKT.adjoint_snd
#print axioms Optimlib.Examples.SemismoothKKT.projection
#print axioms Optimlib.Examples.SemismoothKKT.projection_smul
#print axioms Optimlib.Examples.SemismoothKKT.projection_strong
#print axioms Optimlib.Examples.SemismoothKKT.clarke_snd
#print axioms Optimlib.Examples.SemismoothKKT.clarke_regular
#print axioms Optimlib.Examples.SemismoothKKT.boundary_rates
#print axioms Optimlib.Examples.SemismoothKKT.two_branches
#print axioms Optimlib.Examples.SemismoothKKT.distinct_blocks
#print axioms Optimlib.Examples.SemismoothKKT.singular_boundary
#print axioms Optimlib.Examples.SemismoothKKT.zero_step_loses_duality
#print axioms Optimlib.Examples.SemismoothKKT.nonconvex_root
#print axioms Optimlib.Examples.SemismoothKKT.sdp_rank_one
#print axioms Optimlib.Examples.SemismoothKKT.sdp_negative_slack
