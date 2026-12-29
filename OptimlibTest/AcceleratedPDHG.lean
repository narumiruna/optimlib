import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.AcceleratedPDHG

private noncomputable def quadratic (x : ℝ) : EReal := ↑(‖x‖ ^ 2 / 2 : ℝ)

private noncomputable def constraint := convexIndicator ({0} : Set ℝ)

private noncomputable def I := ContinuousLinearMap.id ℝ ℝ

private theorem data : IsLegendre quadratic := isLegendre_halfNormSq ℝ

private theorem strong : IsStronglyConvex quadratic 1 := by
  unfold quadratic
  rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  refine (convexOn_const (0 : ℝ) convex_univ).congr ?_
  intro x _
  ring

private theorem conjugate : fenchelConjugate constraint = fun _ => 0 := by
  funext y
  simp [constraint, fenchelConjugate_convexIndicator, supportFunction]

private theorem saddle : IsFenchelSaddle quadratic constraint (fun _ => 0) I 0 0 := by
  simp [IsFenchelSaddle, saddleValue, conjugate, quadratic, mem_effectiveDomain]
  intro a
  positivity

private theorem root : √(1 + 2 * 1 * (3 / 2)) = 2 := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]
  norm_num

private theorem prox_quadratic : prox quadratic (3 / 2) (5 / 2) = 1 := by
  have hsub : convexSubdiff quadratic 1 = {1} := by
    apply (hasGradientAt_iff_convexSubdiff_coe_eq_singleton
      (convex_realEpigraph_coe_iff.mp data.convex)).mp
    have h := hasGradientAt_halfSquaredDist (0 : ℝ) 1
    unfold halfSquaredDist at h
    simpa only [sub_zero] using h
  rw [prox_eq_iff data.proper data.convex data.closed (by norm_num), hsub]
  norm_num

section Orbit

variable {τ σ x y z : ℕ → ℝ} (ho : IsAcceleratedPDHGOrbit quadratic constraint I 1 τ σ x y z)
  (ht : τ 0 = 3 / 2) (hs : σ 0 = 1 / 2)

include ho ht hs

theorem product_invariant (k : ℕ) :
    τ k * σ k = 3 / 4 ∧ τ k * σ k * ‖I‖ ^ 2 < 1 ∧ 1 + (k : ℝ) ≤ τ 0 * (τ k)⁻¹ := by
  have ht' : 0 < τ 0 := by norm_num [ht]
  have hr := ho.le_step_ratio zero_lt_one ht' k
  rw [ht, root] at hr
  rw [ho.product_eq zero_lt_one ht' k]
  norm_num [ht, hs, I] at hr ⊢
  exact hr

theorem dual_first (hx : x 0 = 4) (hy : y 0 = -1) :
    z 0 = 4 ∧ y 1 = 1 ∧ x 1 = 1 ∧ acceleratedPDHGTheta 1 (τ 0) = 1 / 2 ∧
      τ 1 = 3 / 4 ∧ σ 1 = 1 ∧ z 1 = -1 / 2 ∧ y 2 = 1 / 2 := by
  have hz : z 0 = 4 := ho.extrapolate_zero.trans hx
  have hy' : y 1 = 1 := by
    rw [ho.dual 0, conjugate, hs, prox_zero (by norm_num), hz, hy]
    norm_num [I]
  have hx' : x 1 = 1 := by
    rw [ho.primal 0, ht, hx, hy']
    convert prox_quadratic using 2
    norm_num [I]
  have hθ : acceleratedPDHGTheta 1 (τ 0) = 1 / 2 := by rw [acceleratedPDHGTheta, ht, root]
  have ht' : τ 1 = 3 / 4 := by rw [ho.primalStep 0, hθ, ht]; norm_num
  have hs' : σ 1 = 1 := by rw [ho.dualStep 0, hθ, hs]; norm_num
  have hz' : z 1 = -1 / 2 := by rw [ho.extrapolate 0, hθ, hx', hx]; norm_num
  refine ⟨hz, hy', hx', hθ, ht', hs', hz', ?_⟩
  rw [ho.dual 1, conjugate, hs', prox_zero zero_lt_one, hz', hy']
  norm_num [I]

end Orbit

theorem distance_rate_infinite_first_gap :
    ∃ τ σ x y z, IsAcceleratedPDHGOrbit quadratic constraint I 1 τ σ x y z ∧
      τ 0 = 3 / 2 ∧ σ 0 = 1 / 2 ∧ x 0 = 4 ∧ y 0 = -1 ∧
      (∀ k, (x k) ^ 2 ≤ 19 / (1 + (k : ℝ)) ^ 2) ∧
      fenchelGap quadratic constraint I.toLinearMap (x 1) (y 1) = ⊤ := by
  obtain ⟨τ, σ, x, y, z, ho, ht, hs, hx, hy⟩ :=
    exists_acceleratedPDHGOrbit quadratic constraint I 1 (3 / 2) (1 / 2) 4 (-1)
  refine ⟨τ, σ, x, y, z, ho, ht, hs, hx, hy, ?_, ?_⟩
  · intro k
    have hg : IsProperFunction constraint := by simp [constraint]
    have hgc : Convex ℝ (realEpigraph constraint) := convex_realEpigraph_convexIndicator
      (convex_singleton _)
    have hgl : LowerSemicontinuous constraint := by
      rw [lowerSemicontinuous_iff_isClosed_realEpigraph, constraint, realEpigraph_convexIndicator]
      exact isClosed_singleton.prod isClosed_Ici
    have h := ho.norm_sub_sq_le zero_lt_one (by norm_num [ht]) (by norm_num [hs])
      data.proper data.closed strong hg hgc hgl saddle (product_invariant ho ht hs 0).2.1 k
    rw [ht, hs, hx, hy, root] at h
    norm_num [Real.norm_eq_abs, sq_abs] at h
    exact h
  · obtain ⟨_, hy', hx', _⟩ := dual_first ho ht hs hx hy
    rw [hx', hy', fenchelGap, fenchelDual, conjugate,
      show fenchelConjugate quadratic = quadratic from fenchelConjugate_halfNormSq]
    norm_num [quadratic, constraint, I]

end Optimlib.Examples.AcceleratedPDHG

#print axioms Optimlib.acceleratedPDHGTheta
#print axioms Optimlib.acceleratedPDHGEnergy
#print axioms Optimlib.IsAcceleratedPDHGOrbit
#print axioms Optimlib.exists_acceleratedPDHGOrbit
#print axioms Optimlib.IsAcceleratedPDHGOrbit.primalStep_pos
#print axioms Optimlib.IsAcceleratedPDHGOrbit.primalStep_antitone
#print axioms Optimlib.IsAcceleratedPDHGOrbit.le_step_ratio
#print axioms Optimlib.IsAcceleratedPDHGOrbit.dualStep_pos
#print axioms Optimlib.IsAcceleratedPDHGOrbit.product_eq
#print axioms Optimlib.IsAcceleratedPDHGOrbit.energy_le
#print axioms Optimlib.IsAcceleratedPDHGOrbit.norm_sub_sq_le
#print axioms Optimlib.Examples.AcceleratedPDHG.product_invariant
#print axioms Optimlib.Examples.AcceleratedPDHG.dual_first
#print axioms Optimlib.Examples.AcceleratedPDHG.distance_rate_infinite_first_gap
