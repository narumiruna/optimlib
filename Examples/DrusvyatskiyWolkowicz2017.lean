/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Facial reduction, dual nonattainment and sensitivity of a singular SDP

An original example motivated by the discussion of degeneracy in
[Drusvyatskiy and Wolkowicz (2017)](https://arxiv.org/abs/1706.03705).
The equations are `X₁₁ + X₂₂ = 2` and `X₃₃ = t` (one-based indices).
At `t = 0` the primal and reduced dual attain `-2`. The original dual has the
same supremum but no maximizer. For `t = s² > 0` both original problems attain
`-2 - 4s` with `s > 0`, ruling out a local Lipschitz bound at the singular data.
-/

set_option autoImplicit false

open Filter Topology
open scoped Matrix RealInnerProductSpace NNReal

noncomputable section

namespace Optimlib.Examples.DrusvyatskiyWolkowicz2017

open SymmetricMatrix

local notation "S₂" => SymmetricMatrix (Fin 2)
local notation "S₃" => SymmetricMatrix (Fin 3)
local notation "K₂" => positiveSemidefiniteCone (Fin 2)
local notation "K₃" => positiveSemidefiniteCone (Fin 3)
local notation "T" => traceCLM (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 2)
local notation "e₂" => (!₂[0, 1] : Y)

/-- Keep the first two coordinates. -/
def U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]

/-- The two measurements are the leading block's trace and the final diagonal entry. -/
def equations : S₃ →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => !₂[X.toMatrix 0 0 + X.toMatrix 1 1, X.toMatrix 2 2]
    map_add' := by
      intro X Z
      ext i
      fin_cases i <;> simp
      ring
    map_smul' := by
      intro a X
      ext i
      fin_cases i <;> simp [mul_add] }

/-- Only the second equation is perturbed. -/
def rhs (t : ℝ) : Y := !₂[2, t]

/-- Both retained coordinates couple to the deleted coordinate, with opposite signs. -/
def cost : S₃ := ofMatrix !![0, 1, 1; 1, 0, -1; 1, -1, 0] (by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl)

/-- The trace pairing with this compressed cost is twice the off-diagonal entry. -/
def reducedCost : S₂ := ofMatrix !![0, 1; 1, 0] (by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl)

/-- The primal value for a general right-hand side, with infeasibility recorded by `⊤`. -/
def value (b : Y) : EReal :=
  optimalValue (fun X => ⟪cost, X⟫) (conicFeasible K₃ equations b)

/-- The symmetric outer product `v vᵀ`. -/
def outer {n : ℕ} (v : Fin n → ℝ) : SymmetricMatrix (Fin n) :=
  ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star v).isHermitian

/-- Coordinates of the original measurement map. -/
theorem equations_apply (X : S₃) :
    equations X = !₂[X.toMatrix 0 0 + X.toMatrix 1 1, X.toMatrix 2 2] := rfl

/-- The second multiplier drops out of the objective precisely when its coefficient is zero. -/
theorem rhs_inner (t : ℝ) (y : Y) : ⟪rhs t, y⟫ = 2 * y 0 + t * y 1 := by
  simp [rhs, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The original slack is `cost - diag(α, α, β)` at a multiplier `y = (α, β)`. -/
theorem adjoint_equations (y : Y) :
    equations.adjoint y = ofMatrix _ (Matrix.isHermitian_diagonal ![y 0, y 0, y 1]) := by
  refine ext_inner_right ℝ fun X => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, equations_apply]
  simp [inner_eq_trace, Matrix.trace_fin_three, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-! ## The exposed face and the trace problem -/

local notation "F" => supportFace K₃ (equations.adjoint e₂)

/-- The chosen coordinate embedding is an isometry. -/
theorem orthonormal_columns : Uᵀ * U = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]

/-- The second measurement is the projector onto the omitted coordinate. -/
theorem exposing_normal : equations.adjoint e₂ = 1 - psdLift U 1 := by
  rw [adjoint_equations]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Matrix.vecHead, Matrix.vecTail, Function.swap]

/-- The second equation exposes a proper face: the normal pairs positively with `I₃`. -/
theorem certificate : FacialCertificate K₃ equations (rhs 0) e₂ := by
  refine ⟨?_, by simp [rhs_inner], 1, Matrix.PosSemidef.one, ?_⟩
  · rw [innerDual_positiveSemidefiniteCone, exposing_normal]
    exact one_sub_psdLift_one_mem orthonormal_columns
  · simp [ContinuousLinearMap.adjoint_inner_left, equations_apply, PiLp.inner_apply,
      Fin.sum_univ_two]

/-- The original equations have no positive definite solution. -/
theorem no_positive_definite : ¬ ∃ X, equations X = rhs 0 ∧ X.toMatrix.PosDef := by
  rintro ⟨X, hX, hp⟩
  have hz : X.toMatrix 2 2 = 0 := congrArg (fun z : Y => z 1) hX
  exact hp.diag_pos.ne' hz

/-- The exposed face consists exactly of PSD matrices lifted with zero last row and column. -/
theorem image_face : psdLift U '' (K₂ : Set S₂) = (F : Set S₃) := by
  rw [psdLift_image_eq_supportFace orthonormal_columns, exposing_normal]

/-- Compression reduces the two equations to a trace and the tautology `0 = 0`. -/
theorem lift_equations (Z : S₂) : equations (psdLift U Z) = !₂[T Z, 0] := by
  rw [equations_apply]
  ext i
  fin_cases i <;>
    simp [U, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.vecMul, dotProduct]

/-- Deleting the tautology preserves the entire original slice under the PSD lift. -/
theorem image_feasible :
    psdLift U '' conicFeasible K₂ T 2 = conicFeasible K₃ equations (rhs 0) := by
  have he : conicFeasible K₂ T 2 = conicFeasible K₂ (equations.comp (psdLift U)) (rhs 0) := by
    ext Z
    rw [mem_sdpFeasible_iff, mem_sdpFeasible_iff, ContinuousLinearMap.comp_apply, lift_equations]
    refine and_congr_left' ⟨fun h => by rw [h]; rfl, ?_⟩
    exact fun h => congrArg (fun z : Y => z 0) h
  rw [he, image_conicFeasible_of_image_eq _ _ image_face, certificate.conicFeasible_eq]

/-- Restricting the original objective to the face gives the leading two-by-two block. -/
theorem cost_compression : (psdLift U).adjoint cost = reducedCost := by
  rw [adjoint_psdLift]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [U, cost, reducedCost, Matrix.mul_apply, Fin.sum_univ_three]

/-- The identity is strictly feasible in the smaller space. -/
theorem reduced_strict : T 1 = 2 ∧ (1 : S₂) ∈ interior (K₂ : Set S₂) :=
  ⟨by norm_num [Matrix.trace_fin_two],
    mem_interior_positiveSemidefiniteCone_iff.mpr Matrix.PosDef.one⟩

/-- A single certified step to the lifted cone. -/
theorem one_step : FacialChain equations (rhs 0) K₃ [e₂] F :=
  .cons certificate (.nil _)

/-- The lift of the identity witnesses relative Slater on the terminal face. -/
theorem terminal : RelativeSlater F equations (rhs 0) := by
  refine relativeSlater_iff.mpr ⟨psdLift U 1, ?_, ?_⟩
  · rw [← image_face, intrinsicInterior_image_linear _ (K₂).convex]
    exact ⟨1, interior_subset_intrinsicInterior reduced_strict.2, rfl⟩
  · rw [lift_equations, reduced_strict.1]
    rfl

/-- No proper subface of the lifted cone contains the feasible set. -/
theorem minimal_face :
    psdLift U '' (K₂ : Set S₂) = minimalFace K₃ (conicFeasible K₃ equations (rhs 0)) :=
  image_face.trans (one_step.eq_minimalFace terminal)

/-- The rank-one matrix generated by `(1,-1)` and the multiplier `-1` are optimal.
The slack is the outer product of `(1,1)`. -/
theorem reduced_optimal :
    outer ![1, -1] ∈ minimizers (fun Z => ⟪reducedCost, Z⟫) (conicFeasible K₂ T 2) ∧
    (-1 : ℝ) ∈ minimizers (fun a => -⟪(2 : ℝ), a⟫) (conicDualFeasible K₂ T reducedCost) ∧
    ⟪reducedCost, outer ![1, -1]⟫ = -2 := by
  have hx : outer ![1, -1] ∈ conicFeasible K₂ T 2 := by
    refine mem_sdpFeasible_iff.mpr ⟨?_, Matrix.posSemidef_vecMulVec_self_star _⟩
    norm_num [outer, Matrix.trace_fin_two, Matrix.vecMulVec_apply]
  have hy : (-1 : ℝ) ∈ conicDualFeasible K₂ T reducedCost := by
    have he : reducedCost - (T).adjoint (-1) = outer ![1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [reducedCost, outer, Matrix.one_apply, Matrix.vecMulVec_apply]
    rw [mem_sdpDualFeasible_iff, he]
    exact Matrix.posSemidef_vecMulVec_self_star _
  have hv : ⟪reducedCost, outer ![1, -1]⟫ = -2 := by
    norm_num [inner_eq_trace, reducedCost, outer, Matrix.trace_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.vecMulVec_apply, Matrix.vecHead, Matrix.vecTail]
  obtain ⟨hp, hd⟩ := conic_optimal_of_eq hx hy (by rw [hv]; norm_num [Real.inner_apply])
  exact ⟨hp, hd, hv⟩

/-- The trace problem has finite minimum `-2`. -/
theorem reduced_value :
    optimalValue (fun Z => ⟪reducedCost, Z⟫) (conicFeasible K₂ T 2) = ((-2 : ℝ) : EReal) := by
  rw [(mem_minimizers_iff_optimalValue.mp reduced_optimal.1).2, reduced_optimal.2.2]

/-- The lifted rank-one optimum solves the original problem. -/
theorem original_optimal :
    psdLift U (outer ![1, -1]) ∈ minimizers (fun X => ⟪cost, X⟫)
      (conicFeasible K₃ equations (rhs 0)) := by
  have h := image_minimizers_eq_of_image_eq (f := fun X => ⟪cost, X⟫)
    (g := fun Z => ⟪reducedCost, Z⟫) image_feasible
    (fun Z _ => by rw [← cost_compression, ContinuousLinearMap.adjoint_inner_left])
  rw [← h]
  exact Set.mem_image_of_mem _ reduced_optimal.1

/-- The unreduced infimum is finite and equals the reduced optimum. -/
theorem original_value : value (rhs 0) = ((-2 : ℝ) : EReal) := by
  unfold value
  rw [(mem_minimizers_iff_optimalValue.mp original_optimal).2,
    ← ContinuousLinearMap.adjoint_inner_left, cost_compression, reduced_optimal.2.2]

/-! ## Attainment on the face versus nonattainment on the original cone -/

local notation "D" => conicDualFeasible K₃ equations cost
local notation "J" => Submodule.subtypeL (coneSpan F)
local notation "R" => conicDualFeasible (spanCone F) (equations.comp J)
  (ContinuousLinearMap.adjoint J cost)

/-- On the face only the first multiplier matters. It is the multiplier of the trace. -/
theorem reduced_dual_iff (y : Y) :
    y ∈ R ↔ y 0 ∈ conicDualFeasible K₂ T reducedCost := by
  have ha : (equations.comp (psdLift U)).adjoint y = (T).adjoint (y 0) := by
    refine ext_inner_right ℝ fun Z => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
      lift_equations, ContinuousLinearMap.adjoint_inner_left]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rw [mem_reduced_dual_iff, ← mem_conicDualFeasible_iff_of_image_eq image_face,
    cost_compression, mem_sdpDualFeasible_iff, mem_sdpDualFeasible_iff, ha]

/-- At `α = -1` the slack has zero quadratic form on `(1,-1,0)` but does not annihilate
this vector: the last entry of the product is `2`, independently of `β`. -/
theorem no_endpoint {y : Y} (hα : y 0 = -1) : y ∉ D := by
  intro hy
  have hp := mem_sdpDualFeasible_iff.mp hy
  let v : Fin 3 → ℝ := ![1, -1, 0]
  have hz : (cost - equations.adjoint y).toMatrix *ᵥ v = 0 := by
    apply hp.dotProduct_mulVec_zero_iff.mp
    rw [adjoint_equations, hα]
    norm_num [cost, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.diagonal_apply]
  have h := congrFun hz 2
  norm_num [adjoint_equations, cost, v, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.diagonal_apply] at h

/-- The general reduced dual theorem gives a maximizer. Its slack is nonnegative
on the face but not on the full cone, so it is not an original certificate. -/
theorem reduced_dual :
    ∃ y ∈ R, y 0 = -1 ∧ ⟪rhs 0, y⟫ = -2 ∧ IsMaxOn (fun w => ⟪rhs 0, w⟫) R y ∧ y ∉ D := by
  obtain ⟨y, hy, he, hm⟩ := reduced_dual_attainment (c := cost) one_step terminal original_value
  have hα : y 0 = -1 := by rw [rhs_inner] at he; linarith
  exact ⟨y, hy, hα, he, hm, no_endpoint hα⟩

/-- Weak duality gives the upper bound. Hitting it would force the forbidden first multiplier. -/
theorem dual_strict {y : Y} (hy : y ∈ D) : ⟪rhs 0, y⟫ < -2 := by
  have hb := conic_weak_duality original_optimal.1 hy
  rw [← ContinuousLinearMap.adjoint_inner_left, cost_compression, reduced_optimal.2.2] at hb
  refine lt_of_le_of_ne hb fun he => ?_
  rw [rhs_inner] at he
  exact no_endpoint (by linarith) hy

/-- A dual feasible family for `s > 0`; the second multiplier is unbounded as `s ↓ 0`. -/
def multiplier (s : ℝ) : Y := !₂[-1 - s, -2 / s]

/-- A sum of two positive multiples of rank-one matrices gives the entire slack. -/
theorem slack_decomposition {s : ℝ} (hs : 0 < s) :
    cost - equations.adjoint (multiplier s) =
      (1 + s / 2) • outer ![1, 1, 0] + (s / 2) • outer ![1, -1, 2 / s] := by
  rw [adjoint_equations]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cost, multiplier, outer, Matrix.diagonal_apply, Matrix.vecMulVec_apply] <;>
    field_simp <;> ring

/-- Every positive scale in the family gives an original dual feasible point. -/
theorem dual_feasible {s : ℝ} (hs : 0 < s) : multiplier s ∈ D := by
  rw [mem_sdpDualFeasible_iff, slack_decomposition hs, toMatrix_add, toMatrix_smul, toMatrix_smul]
  exact ((Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)).add
    ((Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity))

/-- The original dual objectives converge to the primal value along positive scales. -/
theorem dual_approaches :
    Tendsto (fun s => ⟪rhs 0, multiplier s⟫) (𝓝[>] 0) (𝓝 (-2)) := by
  have h : Continuous (fun s : ℝ => 2 * (-1 - s)) := by fun_prop
  simpa [rhs_inner, multiplier] using
    (h.continuousWithinAt (x := 0) (s := Set.Ioi (0 : ℝ))).tendsto

/-- The upper bound `-2` is sharp on the original dual. -/
theorem dual_isLUB : IsLUB ((fun y => ⟪rhs 0, y⟫) '' D) (-2) := by
  constructor
  · rintro _ ⟨y, hy, rfl⟩
    exact (dual_strict hy).le
  · intro r hr
    apply le_of_tendsto dual_approaches
    filter_upwards [eventually_mem_nhdsWithin] with s hs
    exact hr ⟨multiplier s, dual_feasible hs, rfl⟩

/-- The original dual is feasible and there is no duality gap. -/
theorem zero_gap : value (rhs 0) = (↑(sSup ((fun y => ⟪rhs 0, y⟫) '' D)) : EReal) := by
  rw [original_value, dual_isLUB.sSup_eq]

/-- Nevertheless there is no original dual maximizer. -/
theorem dual_not_attained : ¬ ∃ y ∈ D, IsMaxOn (fun w => ⟪rhs 0, w⟫) D y := by
  rintro ⟨y, hy, hm⟩
  apply (dual_strict hy).not_ge
  apply dual_isLUB.2
  rintro _ ⟨z, hz, rfl⟩
  exact hm hz

/-! ## Perturbing the original data -/

/-- Rank-one primal points before compression, now with a nonzero final coordinate for `s > 0`. -/
def primal (s : ℝ) : S₃ := outer ![1, -1, -s]

/-- The final diagonal entry of the rank-one matrix is exactly the data perturbation. -/
theorem primal_feasible (s : ℝ) : primal s ∈ conicFeasible K₃ equations (rhs (s ^ 2)) := by
  refine mem_sdpFeasible_iff.mpr ⟨?_, Matrix.posSemidef_vecMulVec_self_star _⟩
  rw [equations_apply]
  ext i
  fin_cases i <;> norm_num [rhs, primal, outer, Matrix.vecMulVec_apply, sq]

/-- The two off-block entries contribute equally to the change in the objective. -/
theorem primal_cost (s : ℝ) : ⟪cost, primal s⟫ = -2 - 4 * s := by
  simp [inner_eq_trace, cost, primal, outer, Matrix.trace_fin_three, Matrix.vecHead, Matrix.vecTail]
  ring

/-- The second component of the perturbed right-hand side contributes another `-2s`. -/
theorem perturbed_dual_value {s : ℝ} (hs : 0 < s) :
    ⟪rhs (s ^ 2), multiplier s⟫ = -2 - 4 * s := by
  rw [rhs_inner]
  change 2 * (-1 - s) + s ^ 2 * (-2 / s) = _
  rw [sq, mul_assoc s s, mul_div_cancel₀ _ hs.ne']
  ring

/-- With positive perturbation the original primal and dual both attain their optima. -/
theorem perturbed_optimal {s : ℝ} (hs : 0 < s) :
    primal s ∈ minimizers (fun X => ⟪cost, X⟫) (conicFeasible K₃ equations (rhs (s ^ 2))) ∧
    multiplier s ∈ minimizers (fun y => -⟪rhs (s ^ 2), y⟫) D :=
  conic_optimal_of_eq (primal_feasible s) (dual_feasible hs)
    ((primal_cost s).trans (perturbed_dual_value hs).symm)

/-- Exact extended value at a strictly positive perturbation. -/
theorem perturbed_value {s : ℝ} (hs : 0 < s) :
    value (rhs (s ^ 2)) = ((-2 - 4 * s : ℝ) : EReal) := by
  unfold value
  rw [(mem_minimizers_iff_optimalValue.mp (perturbed_optimal hs).1).2, primal_cost]

/-- The value is finite on the whole nonnegative perturbation ray. -/
theorem value_on_ray {t : ℝ} (ht : 0 ≤ t) :
    value (rhs t) = ((-2 - 4 * Real.sqrt t : ℝ) : EReal) := by
  rcases ht.eq_or_lt with rfl | h
  · simpa using original_value
  · simpa only [Real.sq_sqrt ht] using perturbed_value (Real.sqrt_pos.mpr h)

/-- Measure the perturbation in the original two-dimensional data space. -/
theorem rhs_dist {t : ℝ} (ht : 0 ≤ t) : dist (rhs t) (rhs 0) = t := by
  simp [EuclideanSpace.dist_eq, rhs, Fin.sum_univ_two, Real.dist_eq, Real.sqrt_sq ht]

/-- The value changes by `4s` for a data change of size `s²`, not `s`. -/
theorem difference_quotient {s : ℝ} (hs : 0 < s) :
    dist (value (rhs (s ^ 2))).toReal (value (rhs 0)).toReal /
      dist (rhs (s ^ 2)) (rhs 0) = 4 / s := by
  rw [perturbed_value hs, original_value, EReal.toReal_coe, EReal.toReal_coe,
    Real.dist_eq, rhs_dist (sq_nonneg s), abs_of_neg (by linarith)]
  field_simp
  ring

/-- The quotients tend to infinity as the data approach the singular right-hand side. -/
theorem difference_quotient_tendsto :
    Tendsto (fun s => dist (value (rhs (s ^ 2))).toReal (value (rhs 0)).toReal /
      dist (rhs (s ^ 2)) (rhs 0)) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun s : ℝ => 4 / s) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  exact (difference_quotient hs).symm

/-- Even a bound comparing points just to the base point fails in every ball. -/
theorem no_linear_bound (L : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ dist (rhs t) (rhs 0) < δ ∧
      L * dist (rhs t) (rhs 0) < dist (value (rhs t)).toReal (value (rhs 0)).toReal := by
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := eventually_mem_nhdsWithin
  have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id'.mpr (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).pow 2
  obtain ⟨s, hs, hsmall, hlarge⟩ := (hpos.and ((hsq.eventually_lt_const hδ).and
    (difference_quotient_tendsto.eventually_gt_atTop L))).exists
  have hd := rhs_dist (sq_nonneg s)
  exact ⟨s ^ 2, sq_pos_of_pos hs, hd.trans_lt hsmall,
    (lt_div_iff₀ (hd.symm ▸ sq_pos_of_pos hs)).mp hlarge⟩

/-- There is no Lipschitz neighborhood even relative to the set of finite primal values. -/
theorem no_local_lipschitz :
    ¬ ∃ (L : ℝ≥0) (N : Set Y), N ∈ 𝓝[{b | ∃ r : ℝ, value b = r}] (rhs 0) ∧
      LipschitzOnWith L (fun b => (value b).toReal) N := by
  rintro ⟨L, N, hN, hL⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hN
  obtain ⟨t, ht, hsmall, hlarge⟩ := no_linear_bound L hδ
  have htN : rhs t ∈ N := hsub ⟨Metric.mem_ball.mpr hsmall, _, value_on_ray ht.le⟩
  have h₀N : rhs 0 ∈ N := hsub ⟨Metric.mem_ball_self hδ, _, original_value⟩
  exact hlarge.not_ge (hL.dist_le_mul _ htN _ h₀N)

end Optimlib.Examples.DrusvyatskiyWolkowicz2017

#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.U
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.equations
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.rhs
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.cost
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reducedCost
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.value
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.outer
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.equations_apply
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.rhs_inner
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.adjoint_equations
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.orthonormal_columns
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.exposing_normal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.certificate
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.no_positive_definite
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.image_face
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.lift_equations
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.image_feasible
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.cost_compression
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reduced_strict
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.one_step
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.terminal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.minimal_face
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reduced_optimal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reduced_value
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.original_optimal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.original_value
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reduced_dual_iff
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.no_endpoint
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.reduced_dual
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.dual_strict
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.multiplier
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.slack_decomposition
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.dual_feasible
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.dual_approaches
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.dual_isLUB
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.zero_gap
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.dual_not_attained
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.primal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.primal_feasible
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.primal_cost
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.perturbed_dual_value
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.perturbed_optimal
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.perturbed_value
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.value_on_ray
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.rhs_dist
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.difference_quotient
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.difference_quotient_tendsto
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.no_linear_bound
#print axioms Optimlib.Examples.DrusvyatskiyWolkowicz2017.no_local_lipschitz
