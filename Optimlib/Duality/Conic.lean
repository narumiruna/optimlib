/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Duality.Slater
public import Optimlib.Problem.ConicProgram
public import Optimlib.Problem.LinearProgram

/-!
# Strict feasibility and conic duality

The two Slater conditions have different consequences. A strictly feasible primal
point gives dual attainment; a strictly feasible dual slack gives primal attainment.
The values are finite hypotheses, not assertions of primal or dual attainment.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private theorem slope_eq_zero_of_bdd {m a v : ℝ} (h : ∀ t : ℝ, v ≤ a + t * m) : m = 0 := by
  by_contra hm
  have h' := h ((v - 1 - a) / m)
  rw [div_mul_cancel₀ _ hm] at h'
  linarith

variable [FiniteDimensional ℝ X] [CompleteSpace Y]
  {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {c : X} {b : Y} {v : ℝ}

/-- Strict primal feasibility ensures that the finite primal value is attained on the dual side. -/
theorem conic_dual_attainment (hs : ∃ x, A x = b ∧ x ∈ interior (K : Set X))
    (hv : optimalValue (fun x => ⟪c, x⟫) (conicFeasible K A b) = (v : EReal)) :
    ∃ y ∈ conicDualFeasible K A c, ⟪b, y⟫ = v ∧ IsMaxOn (fun w => ⟪b, w⟫) (conicDualFeasible K A c) y := by
  let S := {x | A x = b}
  have hc : Convex ℝ S := (convex_singleton b).linear_preimage A.toLinearMap
  have hf : ConvexOn ℝ S (fun x => ⟪c, x⟫) := (innerSL ℝ c).toLinearMap.convexOn hc
  have hg : ConeConvexOn K S (fun x => -x) := by
    refine ⟨hc, fun x _ z _ t u _ _ _ => ?_⟩
    simp only [smul_neg, ← neg_add, sub_self]
    exact K.zero_mem
  obtain ⟨x₀, he, hint⟩ := hs
  obtain ⟨s, hs, hlo⟩ := exists_lagrangeMultiplier_of_slater hf hg
    ⟨x₀, he, by simpa using hint⟩ (v := v) (by
      intro x hx hk
      rw [neg_neg] at hk
      exact EReal.coe_le_coe_iff.mp ((le_optimalValue_iff.mp hv.ge) x ⟨hx, hk⟩))
  have h (x : X) (hx : A x = b) : v ≤ ⟪c - s, x⟫ := by
    rw [inner_sub_left, real_inner_comm x s, sub_eq_add_neg]
    simpa only [lagrangian, inner_neg_left] using hlo x hx
  have hker : c - s ∈ A.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro d hd
    change A d = 0 at hd
    apply slope_eq_zero_of_bdd (a := ⟪c - s, x₀⟫) (v := v)
    intro t
    simpa only [inner_add_right, real_inner_smul_right] using
      h (x₀ + t • d) (by simp [he, hd])
  rw [A.orthogonal_ker, (A.adjoint.toLinearMap.range.isClosed_of_finiteDimensional).submodule_topologicalClosure_eq]
    at hker
  obtain ⟨y, hy⟩ := hker
  change A.adjoint y = c - s at hy
  have hfeas : y ∈ conicDualFeasible K A c := by
    change c - A.adjoint y ∈ ProperCone.innerDual (K : Set X)
    rwa [hy, sub_sub_cancel]
  have hub (w : Y) (hw : w ∈ conicDualFeasible K A c) : ⟪b, w⟫ ≤ v := by
    rw [← EReal.coe_le_coe_iff, ← hv, le_optimalValue_iff]
    exact fun _ hx => EReal.coe_le_coe_iff.mpr (conic_weak_duality hx hw)
  have hlo' := h x₀ he
  rw [← hy, ContinuousLinearMap.adjoint_inner_left, he, real_inner_comm] at hlo'
  exact ⟨y, hfeas, (hub y hfeas).antisymm hlo', fun w hw => (hub w hw).trans hlo'⟩

/-- A strictly feasible dual slack gives a primal optimizer. The dual is written
as minimization of the negative objective, so its optimal value here is `-v`. -/
theorem conic_primal_attainment
    (hs : ∃ y, c - A.adjoint y ∈ interior (ProperCone.innerDual (K : Set X) : Set X))
    (hv : optimalValue (fun y => -⟪b, y⟫) (conicDualFeasible K A c) = ((-v : ℝ) : EReal)) :
    ∃ x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b), ⟪c, x⟫ = v := by
  let D := ProperCone.innerDual (K : Set X)
  have hf : ConvexOn ℝ Set.univ (fun y => -⟪b, y⟫) :=
    (-(innerSL ℝ b).toLinearMap).convexOn convex_univ
  have hg : ConeConvexOn D Set.univ (fun y => A.adjoint y - c) := by
    refine ⟨convex_univ, fun y _ z _ t u _ _ h => ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, h,
      one_smul, sub_self]
    exact D.zero_mem
  obtain ⟨w, hw⟩ := hs
  obtain ⟨x, hx, hlo⟩ := exists_lagrangeMultiplier_of_slater hf hg
    ⟨w, Set.mem_univ _, by rwa [neg_sub]⟩ (v := -v) (by
      intro y _ hy
      rw [neg_sub] at hy
      exact EReal.coe_le_coe_iff.mp ((le_optimalValue_iff.mp hv.ge) y hy))
  dsimp [D] at hx
  rw [ProperCone.innerDual_innerDual] at hx
  have h (y : Y) : -v ≤ -⟪c, x⟫ + ⟪A x - b, y⟫ := by
    have hi := hlo y (Set.mem_univ _)
    rw [lagrangian, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, real_inner_comm (A x) y] at hi
    rw [inner_sub_left]
    linarith
  have he : A x = b := by
    apply sub_eq_zero.mp
    rw [← inner_self_eq_zero (𝕜 := ℝ)]
    apply slope_eq_zero_of_bdd (a := -⟪c, x⟫) (v := -v)
    intro t
    simpa only [real_inner_smul_right] using h (t • (A x - b))
  have hub : ⟪c, x⟫ ≤ v := by simpa using h 0
  have hl (z : X) (hz : z ∈ conicFeasible K A b) : v ≤ ⟪c, z⟫ := by
    rw [← neg_le_neg_iff, ← EReal.coe_le_coe_iff, ← hv, le_optimalValue_iff]
    exact fun _ hy => EReal.coe_le_coe_iff.mpr (neg_le_neg (conic_weak_duality hz hy))
  exact ⟨x, ⟨⟨he, hx⟩, fun z hz => hub.trans (hl z hz)⟩, hub.antisymm (hl x ⟨he, hx⟩)⟩

variable {ι : Type*} [Fintype ι]

omit [CompleteSpace Y] in
theorem conicFeasible_nonnegOrthant (A : EuclideanSpace ℝ ι →L[ℝ] Y) (b : Y) :
    conicFeasible (nonnegOrthant ι) A b = lpFeasible A b := by
  ext x
  rw [mem_lpFeasible_iff]
  change (A x = b ∧ x ∈ nonnegOrthant ι) ↔ _
  exact and_congr_right fun _ => mem_nonnegOrthant x

theorem conicDualFeasible_nonnegOrthant [FiniteDimensional ℝ Y] (A : EuclideanSpace ℝ ι →L[ℝ] Y) (c : EuclideanSpace ℝ ι) :
    conicDualFeasible (nonnegOrthant ι) A c = lpDualFeasible A c := by
  ext y
  rw [mem_lpDualFeasible_iff]
  change c - A.adjoint y ∈ ProperCone.innerDual (nonnegOrthant ι : Set _) ↔ 0 ≤ c - A.adjoint y
  rw [innerDual_nonnegOrthant]
  exact mem_nonnegOrthant _

end Optimlib
