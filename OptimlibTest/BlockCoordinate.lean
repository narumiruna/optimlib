import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples.BlockCoordinate

theorem one_block (f : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1))
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    blockCoordinateStep f (fun _ z => ↑(r * |z|)) t x 0 =
      proximalGradientStep f (lassoPenalty r) t x := by
  rw [← separableSum_lassoPenalty]
  exact blockCoordinateStep_of_subsingleton (fun _ => isProperFunction_mul_abs r)
    (fun _ => convex_realEpigraph_mul_abs hr) (fun _ => lowerSemicontinuous_mul_abs r) ht x 0

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks := PiLp 2 (fun _ : Fin 2 => Plane)

private noncomputable def b : Plane := !₂[4, 3]
private noncomputable def x : Plane := !₂[3, 6]
private noncomputable def y : Plane := !₂[3, 2]
private noncomputable def f := lassoSmooth (ContinuousLinearMap.id ℝ Plane) b
private noncomputable def g (_ : Fin 2) (z : ℝ) : EReal := ↑((1 : ℝ) * |z|)

theorem lasso_local_update : blockCoordinateStep f g 1 x 1 = y := by
  unfold f g
  rw [blockCoordinateStep_lasso _ _ one_pos one_pos]
  apply PiLp.ext
  intro i
  fin_cases i <;> norm_num [x, y, b, softThreshold, ContinuousLinearMap.adjoint_id]

theorem lasso_descent_sharp :
    let u := blockCoordinateStep f g 1 x 1
    ‖u - x‖ ^ 2 / (2 * 1) = 8 ∧
      compositeValue f (lassoPenalty 1) x - compositeValue f (lassoPenalty 1) u = 8 := by
  dsimp only
  rw [lasso_local_update, ← separableSum_lassoPenalty]
  norm_num [compositeValue, f, lassoSmooth, EuclideanSpace.norm_sq_eq, separableSum,
    Fin.sum_univ_two, x, y, b, ← EReal.coe_add]

theorem fixed_one_not_optimal :
    blockCoordinateStep f g 1 x 0 = x ∧
      x ∉ minimizers (compositeValue f (lassoPenalty 1)) (effectiveDomain (lassoPenalty 1)) := by
  constructor
  · unfold f g
    rw [blockCoordinateStep_lasso _ _ one_pos one_pos]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [x, b, softThreshold, ContinuousLinearMap.adjoint_id]
  · have h := blockCoordinateStep_eq_self_iff (g := g) (convexOn_lassoSmooth _ b)
      (differentiable_lassoSmooth (ContinuousLinearMap.id ℝ Plane) b)
      (fun _ => isProperFunction_mul_abs 1) (fun _ => convex_realEpigraph_mul_abs zero_le_one)
      (fun _ => lowerSemicontinuous_mul_abs 1) one_pos x
    rw [← separableSum_lassoPenalty]
    intro hx
    have he : y = x := lasso_local_update.symm.trans (h.mpr hx 1)
    have he₁ := congrArg (fun w : Plane => w 1) he
    norm_num [x, y] at he₁

theorem group_lasso_local_update :
    let v : Plane := !₂[3, 4]
    let w : Blocks := WithLp.toLp 2 ![0, v]
    let a : Blocks := WithLp.toLp 2 ![v, 0]
    let F := tikhonov (ContinuousLinearMap.id ℝ Blocks) a 0
    let u := blockCoordinateStep F (fun _ z => ↑((2 : ℝ) * ‖z‖)) 1 w 0
    u 0 = !₂[9 / 5, 12 / 5] ∧ u 1 = v := by
  intro v w a F u
  have hv : ‖v‖ = 5 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.norm_sq_eq]
    norm_num [v, Fin.sum_univ_two]
  unfold u F
  rw [blockCoordinateStep_groupLasso _ _ (r := fun _ => 2) (fun _ => zero_lt_two) one_pos,
    ContinuousLinearMap.adjoint_id]
  constructor
  · rw [blockReplace_apply_same]
    norm_num [w, a, blockSoftThreshold, hv]
    apply PiLp.ext
    intro i
    fin_cases i <;> norm_num [v]
  · rw [blockReplace_apply_of_ne _ _ (by decide : (1 : Fin 2) ≠ 0)]
    rfl

#print axioms blockCoordinateStep
#print axioms blockCoordinateStep_apply_same
#print axioms blockCoordinateStep_apply_of_ne
#print axioms blockCoordinateStep_eq_blockReplace
#print axioms blockCoordinateStep_mem
#print axioms blockCoordinateStep_subgradient
#print axioms blockCoordinateStep_zero
#print axioms blockCoordinateStep_descent
#print axioms blockCoordinateStep_eq_self_iff
#print axioms blockCoordinateStep_of_subsingleton
#print axioms isProperFunction_mul_abs
#print axioms lowerSemicontinuous_mul_abs
#print axioms convex_realEpigraph_mul_abs
#print axioms separableSum_lassoPenalty
#print axioms blockCoordinateStep_lasso
#print axioms blockCoordinateStep_groupLasso
#print axioms one_block
#print axioms lasso_local_update
#print axioms lasso_descent_sharp
#print axioms fixed_one_not_optimal
#print axioms group_lasso_local_update

end Optimlib.Examples.BlockCoordinate
