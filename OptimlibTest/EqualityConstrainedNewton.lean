/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "vec" => WithLp.toLp 2 (V := ℝ × ℝ)

private noncomputable def pack : ℝ × ℝ →L[ℝ] Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap

private noncomputable def row₂ := WithLp.sndL 2 ℝ ℝ ℝ

/-- Drop the second coordinate, i.e. `diag(1,0)`. -/
private noncomputable def diag₁ : Plane →L[ℝ] Plane :=
  pack.comp ((WithLp.fstL 2 ℝ ℝ ℝ).prod 0)

private theorem diag₁_apply (u : Plane) : diag₁ u = vec (u.fst, 0) := rfl

private theorem diag₁_symmetric (u v : Plane) : ⟪diag₁ u, v⟫ = ⟪u, diag₁ v⟫ := by
  simp [diag₁_apply, WithLp.prod_inner_apply]

private theorem diag₁_pos (u : Plane) (hu : row₂ u = 0) (hne : u ≠ 0) :
    0 < ⟪diag₁ u, u⟫ := by
  have h : u.fst ≠ 0 := fun h => hne (WithLp.ofLp_injective 2 (Prod.ext h hu))
  simpa [diag₁_apply, WithLp.prod_inner_apply, Real.inner_apply] using sq_pos_of_ne_zero h

/-- The singular Hessian is positive on the kernel of the second coordinate. -/
theorem newton_singular_hessian_invertible_block :
    ¬ diag₁.IsInvertible ∧ (kktBlock row₂ diag₁).IsInvertible := by
  refine ⟨fun hi => ?_, isInvertible_kktBlock (fun t => ⟨vec (0, t), rfl⟩) diag₁_pos⟩
  have h : vec (0, 1) = 0 := hi.injective (by rfl)
  exact one_ne_zero (congrArg WithLp.snd h)

/-- From `(2,1)` the full step `(-2,0)` minimizes a convex quadratic on `x₂ = 1`.
The same displacement is obtained by differentiating on the affine slice. -/
theorem newton_quadratic_on_slice :
    let f := quadraticObjective diag₁ 0
    let x := vec (2, 1)
    let d := vec (-2, 0)
    ConvexOn ℝ univ f ∧ EqualityNewtonDirection row₂ diag₁ (gradient f x) d 0 ∧
      ⟪gradient f x, d⟫ < 0 ∧ minimizers f {y | row₂ y = 1} = {x + d} ∧
      Subtype.val (newtonStep (gradient (fun u : LinearMap.ker row₂.toLinearMap =>
        f (x + (u : Plane)))) 0) = d := by
  intro f x d
  have hg (u : Plane) : gradient f u = diag₁ u := by
    simpa [f] using (hasGradientAt_quadraticObjective diag₁_symmetric 0 u).gradient
  have hd : EqualityNewtonDirection row₂ diag₁ (gradient f x) d 0 := by
    refine ⟨?_, rfl⟩
    rw [hg, map_zero, add_zero]
    exact WithLp.ofLp_injective 2 (Prod.ext rfl (neg_zero : -(0 : ℝ) = 0).symm)
  have hne : d ≠ 0 := by
    intro h
    have he : (-2 : ℝ) = 0 := congrArg WithLp.fst h
    norm_num at he
  have hH : HasFDerivAt (gradient f) diag₁ x := by
    rw [funext hg]
    exact diag₁.hasFDerivAt
  refine ⟨convexOn_quadraticObjective (fun u => ?_) _, hd, hd.descent diag₁_pos hne,
    hd.minimizers_quadraticObjective rfl diag₁_symmetric diag₁_pos, ?_⟩
  · simpa [diag₁_apply, WithLp.prod_inner_apply, Real.inner_apply] using sq_nonneg u.fst
  · have hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y := Eventually.of_forall fun y =>
      (hasGradientAt_quadraticObjective diag₁_symmetric 0 y).differentiableAt
    exact congrArg Subtype.val (hd.newtonStep_restriction hf hH diag₁_pos)

/-- Repeated rows allow a nonzero homogeneous multiplier `(1,-1)`, despite
strict positivity of the Hessian. -/
theorem newton_repeated_rows :
    let I := ContinuousLinearMap.id ℝ ℝ
    let A := pack.comp (I.prod I)
    let w := vec (1, -1)
    w ≠ 0 ∧ kktBlock A I (0, w) = 0 ∧
      EqualityNewtonDirection A I 0 0 w ∧ EqualityNewtonDirection A I 0 0 0 := by
  intro I A w
  have hw : A.adjoint w = 0 := by
    apply ext_inner_right ℝ
    intro t
    rw [A.adjoint_inner_left, inner_zero_left]
    change ⟪vec (1, -1), vec (t, t)⟫ = 0
    simp [WithLp.prod_inner_apply]
  exact ⟨fun h => one_ne_zero (congrArg WithLp.fst h), Prod.ext (by simp [hw]) (map_zero A),
    ⟨by simp [hw], map_zero A⟩, ⟨by simp, map_zero A⟩⟩

/-- A flat tangent direction gives a nonzero homogeneous primal solution even
with a surjective equality map. -/
theorem newton_flat_kernel :
    let d := vec (1, 0)
    Function.Surjective row₂ ∧ d ≠ 0 ∧ kktBlock row₂ 0 (d, 0) = 0 ∧
      EqualityNewtonDirection row₂ 0 0 d 0 ∧ EqualityNewtonDirection row₂ 0 0 0 0 := by
  intro d
  exact ⟨fun t => ⟨vec (0, t), rfl⟩, fun h => one_ne_zero (congrArg WithLp.fst h),
    Prod.ext (by simp) rfl, ⟨by simp, rfl⟩, ⟨by simp, map_zero _⟩⟩

/-- For `x = 2`, starting at `(0,3)` leaves residual `-1` after a half step.
The full step restores feasibility and changes the multiplier by `-5`, not `-2`. -/
theorem newton_infeasible_scalar :
    let I := ContinuousLinearMap.id ℝ ℝ
    let f := quadraticObjective I 0
    let R := kktResidual I 2 f
    let z : ℝ × ℝ := (0, 3)
    let y := newtonStep R z
    (R z).2 = -2 ∧ y = (2, -2) ∧ (y - z).2 = -5 ∧ (R y).2 = 0 ∧
      (R (z + (1 / 2 : ℝ) • (y - z))).2 = -1 := by
  intro I f R z y
  have hg : gradient f = I := by
    funext t
    simpa [f] using (hasGradientAt_quadraticObjective (A := I) (fun _ _ => rfl) 0 t).gradient
  have hH : HasFDerivAt (gradient f) I z.1 := by rw [hg]; exact I.hasFDerivAt
  have hi : (kktBlock I I).IsInvertible := isInvertible_kktBlock (fun t => ⟨t, rfl⟩)
    (fun _ ht hn => False.elim (hn ht))
  have hy : y = (2, -2) := by
    apply (newtonStep_kktResidual_eq_iff 2 hH hi).mpr
    norm_num [hg, I, z]
  refine ⟨by norm_num [R, kktResidual, I, z], hy, by norm_num [hy, z], ?_, ?_⟩
  · exact sub_eq_zero.mpr (newtonStep_kktResidual_feasible 2 hH hi)
  · rw [kktResidual_affine_step 2 hH hi]
    norm_num [kktResidual, I, z]

/-- The singular quadratic has a constant Hessian. Despite a nontrivial kernel
of `A`, the KKT root has an invariant Newton ball with zero error coefficient. -/
theorem newton_slice_root :
    let f := quadraticObjective diag₁ 0
    let p : Plane × ℝ := (vec (0, 1), 0)
    let R := kktResidual row₂ 1 f
    (∃ r, NewtonBall R p r 0) ∧ p.1 ∈ minimizers f {y | row₂ y = 1} := by
  intro f p R
  have hg : gradient f = diag₁ := by
    funext u
    simpa [f] using (hasGradientAt_quadraticObjective diag₁_symmetric 0 u).gradient
  have hH : fderiv ℝ (gradient f) = fun _ => diag₁ := by
    rw [hg]
    exact funext fun _ => diag₁.hasFDerivAt.fderiv
  have hp : R p = 0 := by
    change (gradient f p.1 + row₂.adjoint 0, (1 : ℝ) - 1) = 0
    rw [hg, map_zero, add_zero, sub_self]
    rfl
  constructor
  · have hi : (kktBlock row₂ (fderiv ℝ (gradient f) p.1)).IsInvertible := by
      rw [hH]; exact newton_singular_hessian_invertible_block.2
    have hL : LipschitzOnWith 0 (fderiv ℝ (gradient f)) univ := by
      rw [hH]; exact (LipschitzWith.const _).lipschitzOnWith
    simpa using exists_newtonBall_kktResidual (s := univ) univ_mem hp hi
      (fun _ _ => by rw [hg]; exact diag₁.differentiableAt) hL
  · have hc : ConvexOn ℝ univ f := newton_quadratic_on_slice.1
    simpa using mem_minimizers_of_kktResidual_eq_zero hp hc (mem_univ _)
      (hasGradientAt_quadraticObjective diag₁_symmetric 0 p.1).differentiableAt

/-- For `‖x‖⁴` the Hessian vanishes at zero. The affine equation `x₂ = 1`
can still be repaired, but the totalized inverse returns a zero step which fails
the Newton equation. -/
theorem newton_singular_origin :
    let f := fun x : Plane => (‖x‖ ^ 2) ^ 2
    let R := kktResidual row₂ 1 f
    let J := fderiv ℝ R 0
    ¬ J.IsInvertible ∧ J (vec (0, 1), 0) = -R 0 ∧ newtonStep R 0 = 0 ∧
      J (newtonStep R 0 - 0) ≠ -R 0 := by
  intro f R J
  have hg : gradient f = fun x => (4 * ‖x‖ ^ 2) • x := by
    funext x
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (hasFDerivAt_id (𝕜 := ℝ) x).norm_sq
    refine ((hasDerivAt_pow 2 (‖x‖ ^ 2)).comp_hasFDerivAt x h).congr_fderiv ?_
    ext y
    change (2 : ℕ) * (‖x‖ ^ 2) ^ (2 - 1) * ((2 : ℕ) • ⟪x, y⟫) =
      ⟪(4 * ‖x‖ ^ 2) • x, y⟫
    rw [real_inner_smul_left, two_smul]
    norm_num
    ring
  have hH : HasFDerivAt (𝕜 := ℝ) (gradient f) 0 0 := by
    rw [hg]
    have h := hasFDerivAt_id (𝕜 := ℝ) (0 : Plane)
    simpa using (h.norm_sq.const_mul 4).fun_smul h
  have he : J = kktBlock row₂ 0 :=
    (hasFDerivAt_kktResidual row₂ 1 (z := 0) hH).fderiv
  have hs : ¬ J.IsInvertible := by
    rw [he]
    intro hi
    exact newton_flat_kernel.2.1 (congrArg Prod.fst
      (hi.injective (newton_flat_kernel.2.2.1.trans (map_zero _).symm)))
  have hn : newtonStep R 0 = 0 := by
    change (0 : Plane × ℝ) - J.inverse (R 0) = 0
    rw [ContinuousLinearMap.inverse_of_not_isInvertible hs]
    simp
  have hr : R 0 = (0, -1) := by simp [R, kktResidual, hg]
  refine ⟨hs, ?_, hn, ?_⟩
  · rw [he, hr]
    exact Prod.ext (by simp) (neg_neg _).symm
  · rw [hn, sub_self, map_zero, hr]
    simp [Prod.ext_iff]

end Optimlib.Examples

#print axioms Optimlib.kktBlock
#print axioms Optimlib.kktBlock_apply
#print axioms Optimlib.isInvertible_kktBlock
#print axioms Optimlib.existsUnique_kktBlock
#print axioms Optimlib.EqualityNewtonDirection
#print axioms Optimlib.existsUnique_equalityNewtonDirection
#print axioms Optimlib.EqualityNewtonDirection.inner_eq_of_tangent
#print axioms Optimlib.EqualityNewtonDirection.inner_eq
#print axioms Optimlib.EqualityNewtonDirection.descent
#print axioms Optimlib.EqualityNewtonDirection.feasible
#print axioms Optimlib.EqualityNewtonDirection.minimizers_model
#print axioms Optimlib.EqualityNewtonDirection.minimizers_quadraticObjective
#print axioms Optimlib.EqualityNewtonDirection.newtonStep_restriction
#print axioms Optimlib.kktResidual
#print axioms Optimlib.hasFDerivAt_kktResidual
#print axioms Optimlib.newtonStep_kktResidual_eq_iff
#print axioms Optimlib.newtonStep_kktResidual_feasible
#print axioms Optimlib.kktResidual_affine_step
#print axioms Optimlib.newtonStep_kktResidual_direction
#print axioms Optimlib.lipschitzOnWith_fderiv_kktResidual
#print axioms Optimlib.exists_newtonBall_kktResidual
#print axioms Optimlib.exists_kktResidual_convergence
#print axioms Optimlib.mem_minimizers_of_kktResidual_eq_zero
#print axioms Optimlib.Examples.newton_singular_hessian_invertible_block
#print axioms Optimlib.Examples.newton_quadratic_on_slice
#print axioms Optimlib.Examples.newton_repeated_rows
#print axioms Optimlib.Examples.newton_flat_kernel
#print axioms Optimlib.Examples.newton_infeasible_scalar
#print axioms Optimlib.Examples.newton_slice_root
#print axioms Optimlib.Examples.newton_singular_origin
