/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- For the constant nonnegative ray the graph has a downward normal at height zero. -/
theorem coderivative_constant_ray :
    0 ∈ regularCoderivative (fun _ : ℝ => Set.Ici (0 : ℝ)) 2 0 1 := by
  rw [mem_regularCoderivative_iff]
  refine mem_regularNormalConeAt_of_inner_nonpos (by simp) fun p hp => ?_
  change 0 ≤ p.snd at hp
  simpa [WithLp.prod_inner_apply] using hp

/-- A negative height is off the graph, even for the limiting coderivative. -/
theorem coderivative_constant_ray_off_graph :
    0 ∉ limitingCoderivative (fun _ : ℝ => Set.Ici (0 : ℝ)) 2 (-1) 1 := by
  rw [mem_limitingCoderivative_iff]
  intro h
  have hp := mem_setValuedGraph.mp h.1
  norm_num at hp

local notation "V" => WithLp 2 (ℝ × ℝ)

/-- The coordinate change from a pair to the projection input and output. -/
noncomputable def graphCoordinates : V ≃L[ℝ] V where
  toFun p := WithLp.toLp 2 (p.fst - p.snd, p.fst)
  invFun p := WithLp.toLp 2 (p.snd, p.snd - p.fst)
  map_add' p q := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (add_sub_add_comm p.fst q.fst p.snd q.snd) rfl
  map_smul' a p := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (smul_sub a p.fst p.snd).symm rfl
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (sub_sub_cancel p.fst p.snd))
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (sub_sub_cancel p.snd p.fst) rfl)

theorem graphCoordinates_adjoint (a b : ℝ) :
    graphCoordinates.toContinuousLinearMap.adjoint (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (a + b, -a) := by
  apply ext_inner_right ℝ
  intro p
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪WithLp.toLp 2 (a, b), WithLp.toLp 2 (p.fst - p.snd, p.fst)⟫ = _
  simp [WithLp.prod_inner_apply]
  ring

/-- Both coderivatives give the transpose, with the minus sign on the second component. -/
theorem coderivative_graphCoordinates (x : V) :
    let F := fun z => ({graphCoordinates z} : Set V)
    let v : V := WithLp.toLp 2 (1, 2)
    regularCoderivative F x (graphCoordinates x) v = {WithLp.toLp 2 (3, -1)} ∧
      limitingCoderivative F x (graphCoordinates x) v = {WithLp.toLp 2 (3, -1)} := by
  let A := graphCoordinates.toContinuousLinearMap
  have h := graphCoordinates_adjoint 1 2
  norm_num at h
  exact ⟨(regularCoderivative_continuousLinearMap A x _).trans (congrArg _ h),
    (limitingCoderivative_continuousLinearMap A x _).trans (congrArg _ h)⟩

/-- Neither the forward map nor the negative transpose gives the correct coderivative. -/
theorem coderivative_graphCoordinates_wrong_maps (x : V) :
    let F := fun z => ({graphCoordinates z} : Set V)
    let v : V := WithLp.toLp 2 (1, 2)
    graphCoordinates v ∉ regularCoderivative F x (graphCoordinates x) v ∧
      -graphCoordinates.toContinuousLinearMap.adjoint v ∉
        limitingCoderivative F x (graphCoordinates x) v := by
  intro F v
  obtain ⟨hr, hl⟩ := coderivative_graphCoordinates x
  dsimp [F, v]
  rw [hr, hl, graphCoordinates_adjoint]
  constructor
  · intro h
    have he := congrArg WithLp.snd (Set.mem_singleton_iff.mp h)
    change (1 : ℝ) = -1 at he
    norm_num at he
  · intro h
    have he := congrArg WithLp.snd (Set.mem_singleton_iff.mp h)
    norm_num at he

/-- The inverse transpose sends the vertical normal of the horizontal axis to a
normal of the diagonal. -/
theorem normal_graphCoordinates_inverse_adjoint :
    let S := setValuedGraph fun _ : ℝ => {(0 : ℝ)}
    let n : V := WithLp.toLp 2 (0, 1)
    let m : V := WithLp.toLp 2 (-1, 1)
    graphCoordinates.symm.toContinuousLinearMap.adjoint n = m ∧
      m ∈ regularNormalConeAt (graphCoordinates '' S) (graphCoordinates 0) ∧
      m ∈ limitingNormalConeAt (graphCoordinates '' S) (graphCoordinates 0) := by
  intro S n m
  have h : graphCoordinates.symm.toContinuousLinearMap.adjoint n = m := by
    apply ext_inner_right ℝ
    intro p
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪n, WithLp.toLp 2 (p.snd, p.snd - p.fst)⟫ = _
    simp [n, m, WithLp.prod_inner_apply]
    ring
  have hr : n ∈ regularNormalConeAt S 0 := by
    unfold n
    rw [← neg_neg (1 : ℝ)]
    change 0 ∈ regularCoderivative (fun z => {(0 : ℝ →ₗ[ℝ] ℝ) z}) 0
      ((0 : ℝ →ₗ[ℝ] ℝ) 0) (-1)
    rw [regularCoderivative_linearMap]
    simp
  rw [regularNormalConeAt_image, limitingNormalConeAt_image]
  exact ⟨h, ⟨n, hr, h⟩, ⟨n, regularNormalConeAt_subset_limitingNormalConeAt S 0 hr, h⟩⟩

/-- Omitting either the inverse or the transpose fails even for the horizontal axis. -/
theorem normal_graphCoordinates_wrong_maps :
    let S := setValuedGraph fun _ : ℝ => {(0 : ℝ)}
    let n : V := WithLp.toLp 2 (0, 1)
    graphCoordinates.toContinuousLinearMap.adjoint n ∉
        limitingNormalConeAt (graphCoordinates '' S) (graphCoordinates 0) ∧
      graphCoordinates.symm n ∉
        regularNormalConeAt (graphCoordinates '' S) (graphCoordinates 0) := by
  intro S n
  have h (a b : ℝ) :
      WithLp.toLp 2 (a, b) ∈ limitingNormalConeAt (graphCoordinates '' S) (graphCoordinates 0) ↔
        a + b = 0 := by
    rw [mem_limitingNormalConeAt_image_iff, graphCoordinates_adjoint]
    change a + b ∈ limitingCoderivative (fun z => {(0 : ℝ →ₗ[ℝ] ℝ) z}) 0
      ((0 : ℝ →ₗ[ℝ] ℝ) 0) a ↔ _
    rw [limitingCoderivative_linearMap]
    simp
  constructor
  · dsimp [n]
    rw [graphCoordinates_adjoint, h]
    norm_num
  · intro hr
    have hl := regularNormalConeAt_subset_limitingNormalConeAt _ _ hr
    have he := (h 1 (1 - 0)).mp hl
    norm_num at he

end Optimlib.Examples

#print axioms Optimlib.setValuedGraph
#print axioms Optimlib.mem_setValuedGraph
#print axioms Optimlib.regularCoderivative
#print axioms Optimlib.mem_regularCoderivative_iff
#print axioms Optimlib.limitingCoderivative
#print axioms Optimlib.mem_limitingCoderivative_iff
#print axioms Optimlib.regularCoderivative_continuousLinearMap
#print axioms Optimlib.limitingCoderivative_continuousLinearMap
#print axioms Optimlib.regularCoderivative_linearMap
#print axioms Optimlib.limitingCoderivative_linearMap
#print axioms Optimlib.mem_regularNormalConeAt_image_iff
#print axioms Optimlib.mem_limitingNormalConeAt_image_iff
#print axioms Optimlib.regularNormalConeAt_image
#print axioms Optimlib.limitingNormalConeAt_image
#print axioms Optimlib.Examples.coderivative_constant_ray
#print axioms Optimlib.Examples.coderivative_constant_ray_off_graph
#print axioms Optimlib.Examples.graphCoordinates
#print axioms Optimlib.Examples.graphCoordinates_adjoint
#print axioms Optimlib.Examples.coderivative_graphCoordinates
#print axioms Optimlib.Examples.coderivative_graphCoordinates_wrong_maps
#print axioms Optimlib.Examples.normal_graphCoordinates_inverse_adjoint
#print axioms Optimlib.Examples.normal_graphCoordinates_wrong_maps
