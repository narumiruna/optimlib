/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Projection estimates, feasible starts and a flat monotone field
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace NNReal

namespace Optimlib.Examples.VIResidual

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {C : Set H} {t : ℝ}

theorem prox_projection (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C) (ht : 0 < t) :
    prox (convexIndicator C) t = metricProjection hne hcl hc ∧
      IsFirmlyNonexpansive (prox (convexIndicator C) t) ∧
      LipschitzWith 1 (reflectedResolvent (metricProjection hne hcl hc)) := by
  have he : prox (convexIndicator C) t = metricProjection hne hcl hc := by
    funext z
    rw [prox_convexIndicator_eq_iff hne hcl hc ht, mem_minimizers_halfSquaredDist_iff hc,
      ← metricProjection_eq_iff hne hcl hc]
  rw [he]
  have hf := isFirmlyNonexpansive_metricProjection hne hcl hc
  exact ⟨rfl, hf, isFirmlyNonexpansive_iff_reflection.mp hf⟩

theorem interval : metricProjection (nonempty_Icc.mpr (show (1 : ℝ) ≤ 2 by norm_num))
    isClosed_Icc (convex_Icc _ _) 3 = 2 := by
  rw [metricProjection_eq_iff]
  exact ⟨by norm_num, fun y hy => by rw [Real.inner_apply]; linarith [hy.2]⟩

private theorem ray_nonempty : (Ici (0 : ℝ)).Nonempty := ⟨0, by simp⟩

theorem infeasible_start : naturalResidual ray_nonempty isClosed_Ici (convex_Ici _) (fun _ => 2)
    1 (-1) = -1 := by
  rw [naturalResidual, viStep, sub_eq_self, metricProjection_eq_iff]
  refine ⟨by simp, fun y hy => ?_⟩
  change 0 ≤ y at hy
  norm_num [Real.inner_apply]
  linarith

theorem zero_step : naturalResidual ray_nonempty isClosed_Ici (convex_Ici _) (fun _ => -1) 0 0 = 0 ∧
    ¬ IsVISolution (Ici (0 : ℝ)) (fun _ => -1) 0 := by
  refine ⟨?_, fun h => ?_⟩
  · rw [naturalResidual, viStep, zero_smul, sub_zero, metricProjection_of_mem _ _ _ (by simp), sub_self]
  · have := h.2 1 (by simp)
    norm_num [Real.inner_apply] at this

private theorem strong : IsStronglyMonotoneOn univ (fun x : ℝ => 2 * x - 4) 2 := by
  intro x _ y _
  rw [Real.inner_apply, Real.norm_eq_abs, sq_abs]
  linarith

private theorem lip : LipschitzOnWith 2 (fun x : ℝ => 2 * x - 4) univ := by
  refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
  rw [dist_sub_right, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    NNReal.coe_ofNat, Real.dist_eq]

theorem sharp :
    let F := fun x : ℝ => 2 * x - 4
    let R := naturalResidual univ_nonempty isClosed_univ convex_univ F (1 / 4)
    let ρ := viFactor 2 2 (1 / 4)
    ‖R 0‖ = (1 - ρ) * ‖(0 : ℝ) - 2‖ ∧ ∀ x, (1 - ρ) * ‖x - 2‖ ≤ ‖R x‖ := by
  have hp : IsVISolution univ (fun x : ℝ => 2 * x - 4) 2 :=
    ⟨mem_univ _, fun y _ => by norm_num⟩
  have hr : viFactor 2 2 (1 / 4) = 1 / 2 := by
    rw [viFactor, Real.sqrt_eq_iff_eq_sq] <;> norm_num
  refine ⟨?_, fun x => (naturalResidual_bounds univ_nonempty isClosed_univ convex_univ strong lip
    (by norm_num) (by norm_num) (by norm_num) (mem_univ x) hp).1⟩
  rw [naturalResidual, viStep, metricProjection_of_mem _ _ _ (mem_univ _), hr]
  norm_num [Real.norm_eq_abs]

theorem zero_factor : viFactor 2 2 (1 / 2) = 0 ∧ ∀ x : ℝ, ∀ n : ℕ, 0 < n →
    (viStep univ_nonempty isClosed_univ convex_univ (fun x => 2 * x - 4) (1 / 2))^[n] x = 2 := by
  have hr : viFactor 2 2 (1 / 2) = 0 := by norm_num [viFactor]
  obtain ⟨p, hp, hu, hk⟩ := exists_viStep_tendsto univ_nonempty isClosed_univ convex_univ
    strong lip (by norm_num) (by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  have he := hu 2 ⟨mem_univ _, fun y _ => by norm_num⟩
  refine ⟨hr, fun x n hn => ?_⟩
  have h := (hk x (mem_univ x)).1 n
  rw [← he, NNReal.coe_ofNat, hr, zero_pow hn.ne', zero_mul] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

theorem singleton : ∃! p : ℝ, IsVISolution {3} (fun _ => 7) p := by
  refine existsUnique_viSolution_of_stronglyMonotone (singleton_nonempty 3) isClosed_singleton
    (convex_singleton _) (μ := 5) ?_ (L := 0) ?_ (by norm_num)
  · intro x hx y hy
    simp [mem_singleton_iff.mp hx, mem_singleton_iff.mp hy]
  · exact (LipschitzWith.of_dist_le_mul fun _ _ => by simp).lipschitzOnWith

private theorem unit_ne : (Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩

def cube (x : ℝ) : ℝ := x ^ 3

private theorem cube_factor (x y : ℝ) : cube x - cube y = (x - y) * (x ^ 2 + x*y + y ^ 2) := by
  unfold cube
  ring

private theorem factor_nonneg (x y : ℝ) : 0 ≤ x ^ 2 + x*y + y ^ 2 := by
  nlinarith [sq_nonneg (x + y)]

theorem flat_field : IsStronglyMonotoneOn (Icc (-1) 1) cube 0 ∧
    LipschitzOnWith 3 cube (Icc (-1) 1) ∧ IsVISolution (Icc (-1) 1) cube 0 := by
  refine ⟨?_, ?_, ⟨by norm_num, fun _ _ => by simp [cube]⟩⟩
  · intro x _ y _
    rw [Real.inner_apply, cube_factor, zero_mul, mul_right_comm, ← sq]
    exact mul_nonneg (sq_nonneg _) (factor_nonneg x y)
  · apply LipschitzOnWith.of_dist_le_mul
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    rw [Real.dist_eq, Real.dist_eq, cube_factor, abs_mul, abs_of_nonneg (factor_nonneg x y),
      mul_comm, NNReal.coe_ofNat]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [sq_nonneg (x - y)]

theorem flat_no_bound : ¬ ∃ K : ℝ, ∀ x ∈ Icc (-1 : ℝ) 1,
    ‖x - 0‖ ≤ K * ‖naturalResidual unit_ne isClosed_Icc (convex_Icc _ _) cube 1 x‖ := by
  rintro ⟨K, h⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max K 1)
  obtain ⟨hK, hn'⟩ := max_lt_iff.mp hn
  let x := (n : ℝ)⁻¹
  have hx : 0 < x := by unfold x; positivity
  have hx' : x ≤ 1 := inv_le_one_of_one_le₀ hn'.le
  have hc : cube x ≤ x := by simpa [cube] using pow_le_of_le_one hx.le hx' (by decide : 3 ≠ 0)
  have hm : x - (1 : ℝ) • cube x ∈ Icc (-1 : ℝ) 1 := by
    have : 0 ≤ cube x := by unfold cube; positivity
    rw [one_smul]
    exact ⟨by linarith, by linarith⟩
  have hh := h x ⟨by linarith, hx'⟩
  rw [naturalResidual, viStep, metricProjection_of_mem _ _ _ hm, one_smul, sub_sub_cancel,
    sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx, cube, abs_of_pos (by positivity)] at hh
  have hn0 : (0 : ℝ) < n := by linarith
  unfold x at hh
  field_simp at hh
  nlinarith

end Optimlib.Examples.VIResidual

#print axioms Optimlib.IsStronglyMonotoneOn
#print axioms Optimlib.metricProjection
#print axioms Optimlib.metricProjection_eq_iff
#print axioms Optimlib.metricProjection_mem
#print axioms Optimlib.metricProjection_inner
#print axioms Optimlib.metricProjection_of_mem
#print axioms Optimlib.isFirmlyNonexpansive_metricProjection
#print axioms Optimlib.lipschitzWith_metricProjection
#print axioms Optimlib.metricProjection_cone
#print axioms Optimlib.viStep
#print axioms Optimlib.naturalResidual
#print axioms Optimlib.continuousOn_viStep
#print axioms Optimlib.continuousOn_naturalResidual
#print axioms Optimlib.naturalResidual_eq_zero_iff
#print axioms Optimlib.naturalResidual_cone
#print axioms Optimlib.naturalResidual_nonnegOrthant
#print axioms Optimlib.viFactor
#print axioms Optimlib.viFactor_lt_one
#print axioms Optimlib.viFactor_sq
#print axioms Optimlib.viStep_sub_le
#print axioms Optimlib.exists_viStep_tendsto
#print axioms Optimlib.existsUnique_viSolution_of_stronglyMonotone
#print axioms Optimlib.naturalResidual_bounds
#print axioms Optimlib.Examples.VIResidual.prox_projection
#print axioms Optimlib.Examples.VIResidual.interval
#print axioms Optimlib.Examples.VIResidual.infeasible_start
#print axioms Optimlib.Examples.VIResidual.zero_step
#print axioms Optimlib.Examples.VIResidual.sharp
#print axioms Optimlib.Examples.VIResidual.zero_factor
#print axioms Optimlib.Examples.VIResidual.singleton
#print axioms Optimlib.Examples.VIResidual.cube
#print axioms Optimlib.Examples.VIResidual.flat_field
#print axioms Optimlib.Examples.VIResidual.flat_no_bound
