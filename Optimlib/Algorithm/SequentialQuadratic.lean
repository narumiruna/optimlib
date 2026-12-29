/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Algorithm.WorkingSetRows
public import Optimlib.Problem.QuadraticProgram
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Sequential quadratic programming

At zero displacement, the mixed QP certificate is precisely the original KKT
system. For nonlinear equalities, the exact Hessian uses the old multiplier;
the QP returns the new multiplier, not its increment. The full update is a
Newton step on the primal-dual residual, even from an infeasible point.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {E F ι κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {f : E → ℝ} {x c : E}

section Mixed

variable [Fintype ι] [Fintype κ] {g : ι → E → ℝ} {h : κ → E → ℝ}
  {a : ι → E} {d : κ → E} {μ : ι → ℝ} {ν : κ → ℝ}

/-- A zero-step certificate uses the actual gradients, with the negatives of the
constraint values as right sides. It does not require any curvature condition. -/
theorem sqp_zero_iff_kkt (B : E →L[ℝ] E) (hf : HasGradientAt f c x)
    (hg : ∀ i, HasGradientAt (g i) (a i) x) (hh : ∀ j, HasGradientAt (h j) (d j) x) :
    QPCertificate B (-c) a (fun i => -g i x) d (fun j => -h j x) 0 μ ν ↔
      NLP.KKT f g h x μ ν := by
  constructor <;> intro hc <;> refine ⟨?_, hc.nonneg, ?_, ?_⟩
  · simpa [qpFeasible, NLP.feasibleSet] using hc.feasible
  · simpa using hc.complementary
  · simpa [hf.gradient, fun i => (hg i).gradient, fun j => (hh j).gradient] using hc.stationarity
  · simpa [qpFeasible, NLP.feasibleSet] using hc.feasible
  · simpa using hc.complementary
  · simpa [hf.gradient, fun i => (hg i).gradient, fun j => (hh j).gradient] using hc.stationarity

/-- With a symmetric positive semidefinite model, a KKT point needs no displacement
for global minimization of the linearized QP. -/
theorem sqp_zero_mem_minimizers {B : E →L[ℝ] E} (hf : HasGradientAt f c x)
    (hg : ∀ i, HasGradientAt (g i) (a i) x) (hh : ∀ j, HasGradientAt (h j) (d j) x)
    (hk : NLP.KKT f g h x μ ν) (hs : ∀ u v, ⟪B u, v⟫ = ⟪u, B v⟫)
    (hpos : ∀ u, 0 ≤ ⟪B u, u⟫) :
    0 ∈ minimizers (quadraticObjective B (-c))
      (qpFeasible a (fun i => -g i x) d (fun j => -h j x)) :=
  ((sqp_zero_iff_kkt B hf hg hh).mpr hk).mem_minimizers hs hpos

end Mixed

/-! ## Nonlinear equality constraints -/

variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {h : E → F} {z y p : E × F}

/-- The equality Lagrangian with the multiplier held fixed. -/
noncomputable def sqpLagrangian (f : E → ℝ) (h : E → F) (w : F) (x : E) : ℝ :=
  f x + ⟪w, h x⟫

/-- The exact model Hessian uses the multiplier at the current point `z`. -/
noncomputable def sqpHessian (f : E → ℝ) (h : E → F) (z : E × F) : E →L[ℝ] E :=
  fderiv ℝ (gradient (sqpLagrangian f h z.2)) z.1

/-- The stationarity and equality residuals, in that order. -/
noncomputable def sqpResidual (f : E → ℝ) (h : E → F) (z : E × F) : E × F :=
  (gradient f z.1 + (fderiv ℝ h z.1).adjoint z.2, h z.1)

/-- Stacking scalar equalities gives exactly the gradient rows in the QP. -/
theorem hasFDerivAt_sqpRows [Fintype κ] {h : κ → E → ℝ} {d : κ → E}
    (hh : ∀ j, HasGradientAt (h j) (d j) x) :
    HasFDerivAt (fun y => WithLp.toLp 2 fun j => h j y) (rowMap d) x := by
  have hd : HasFDerivAt (fun y j => h j y) (ContinuousLinearMap.pi fun j => innerSL ℝ (d j)) x :=
    hasFDerivAt_pi.mpr fun j => (hh j).hasFDerivAt
  exact (EuclideanSpace.equiv κ ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp x hd

/-- With row multipliers, the stationarity component is the usual finite sum. -/
theorem sqpResidual_rows [Fintype κ] {h : κ → E → ℝ} {d : κ → E}
    (hf : HasGradientAt f c x) (hh : ∀ j, HasGradientAt (h j) (d j) x) (ν : κ → ℝ) :
    sqpResidual f (fun y => WithLp.toLp 2 fun j => h j y) (x, WithLp.toLp 2 ν) =
      (c + ∑ j, ν j • d j, WithLp.toLp 2 fun j => h j x) := by
  simp [sqpResidual, hf.gradient, (hasFDerivAt_sqpRows hh).fderiv, adjoint_rowMap_apply]

/-- The derivative in the primal variable includes the adjoint of the constraint derivative. -/
theorem gradient_sqpLagrangian (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x)
    (w : F) : gradient (sqpLagrangian f h w) x = gradient f x + (fderiv ℝ h x).adjoint w := by
  have hd := hf.hasFDerivAt.fun_add ((innerSL ℝ w).hasFDerivAt.comp x hh.hasFDerivAt)
  apply ext_inner_right ℝ
  intro u
  rw [inner_gradient_left, inner_add_left, inner_gradient_left, ContinuousLinearMap.adjoint_inner_left]
  exact congrArg (fun L : E →L[ℝ] ℝ => L u) hd.fderiv

omit [FiniteDimensional ℝ F] in
private theorem hasFDerivAt_sqpGradient (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1) :
    HasFDerivAt (gradient (sqpLagrangian f h z.2)) (sqpHessian f h z) z.1 := by
  let R : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffAt ℝ 2 (sqpLagrangian f h z.2) z.1 :=
    hf.add ((innerSL ℝ z.2).contDiff.contDiffAt.comp z.1 hh)
  exact (R.differentiableAt.comp z.1
    ((hL.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)).hasFDerivAt

omit [FiniteDimensional ℝ F] in
/-- The fixed-multiplier Hessian is symmetric by equality of the mixed derivatives. -/
theorem sqpHessian_symmetric (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1)
    (u v : E) : ⟪sqpHessian f h z u, v⟫ = ⟪u, sqpHessian f h z v⟫ := by
  let R : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hL : ContDiffAt ℝ 2 (sqpLagrangian f h z.2) z.1 :=
    hf.add ((innerSL ℝ z.2).contDiff.contDiffAt.comp z.1 hh)
  have he : HasFDerivAt (fderiv ℝ (sqpLagrangian f h z.2)) (R.comp (sqpHessian f h z)) z.1 := by
    rw [← toDual_comp_gradient]
    exact R.hasFDerivAt.comp z.1 (hasFDerivAt_sqpGradient hf hh)
  have hs := hL.isSymmSndFDerivAt (by simp) u v
  rw [he.fderiv] at hs
  rw [real_inner_comm _ u]
  exact hs

/-- Differentiate the residual jointly. The multiplier increment vanishes at the
base point, so its product with `Dh*` contributes only the upper-right block. -/
theorem hasFDerivAt_sqpResidual (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1) :
    HasFDerivAt (sqpResidual f h) (kktBlock (fderiv ℝ h z.1) (sqpHessian f h z)) z := by
  let P := ContinuousLinearMap.fst ℝ E F
  let Q := ContinuousLinearMap.snd ℝ E F
  let T : (E →L[ℝ] F) →L[ℝ] (F →L[ℝ] E) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  have hA := ((hh.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hterm : HasFDerivAt (fun y => (fderiv ℝ h y.1).adjoint (y.2 - z.2))
      ((fderiv ℝ h z.1).adjoint.comp Q) z := by
    have ht := (T.hasFDerivAt.comp z.1 hA).comp z P.hasFDerivAt
    refine (ht.clm_apply (Q.hasFDerivAt.sub_const z.2)).congr_fderiv ?_
    change _ + ContinuousLinearMap.flip _ (z.2 - z.2) = _
    rw [sub_self, map_zero, add_zero]
    rfl
  have hG := (hasFDerivAt_sqpGradient hf hh).comp z P.hasFDerivAt
  have hD := (hh.differentiableAt two_ne_zero).hasFDerivAt.comp z P.hasFDerivAt
  refine ((hG.fun_add hterm).prodMk hD).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (hf.eventually (by simp)),
    continuous_fst.continuousAt.eventually (hh.eventually (by simp))] with y hyf hyh
  change (_, _) = (gradient (sqpLagrangian f h z.2) y.1 + _, h y.1)
  rw [gradient_sqpLagrangian (hyf.differentiableAt two_ne_zero) (hyh.differentiableAt two_ne_zero),
    map_sub, add_assoc, add_sub_cancel]

/-! ## Full SQP updates -/

/-- `y.1 - z.1` is the displacement; `y.2` is the new multiplier. The second
equation enforces the linearized equality, not necessarily `h y.1 = 0`. -/
structure SQPStep (f : E → ℝ) (h : E → F) (z y : E × F) : Prop where
  stationarity : sqpHessian f h z (y.1 - z.1) + (fderiv ℝ h z.1).adjoint y.2 = -gradient f z.1
  feasible : fderiv ℝ h z.1 (y.1 - z.1) = -h z.1

/-- With positive curvature on tangent directions, the displacement is the unique
minimizer of the linearized QP. No definiteness off the kernel is required. -/
theorem SQPStep.minimizers (hy : SQPStep f h z y)
    (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1)
    (hpos : ∀ u, fderiv ℝ h z.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h z u, u⟫) :
    minimizers (quadraticObjective (sqpHessian f h z) (-gradient f z.1))
      {d | fderiv ℝ h z.1 d = -h z.1} = {y.1 - z.1} := by
  have hs := sqpHessian_symmetric hf hh
  have hd : EqualityNewtonDirection (fderiv ℝ h z.1) (sqpHessian f h z)
      (gradient (quadraticObjective (sqpHessian f h z) (-gradient f z.1)) (y.1 - z.1)) 0 y.2 := by
    refine ⟨?_, map_zero _⟩
    rw [map_zero, zero_add, (hasGradientAt_quadraticObjective hs _ _).gradient,
      ← hy.stationarity, neg_sub, add_sub_cancel_left]
  simpa only [add_zero] using hd.minimizers_quadraticObjective hy.feasible hs hpos

/-- A full SQP update with the exact Hessian is equivalent to a Newton update
of the primal-dual residual. This holds without a feasible start. -/
theorem sqp_eq_newton (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1)
    (hA : Function.Surjective (fderiv ℝ h z.1))
    (hpos : ∀ u, fderiv ℝ h z.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h z u, u⟫) :
    SQPStep f h z y ↔ newtonStep (sqpResidual f h) z = y := by
  have he := (hasFDerivAt_sqpResidual hf hh).fderiv
  have hi := isInvertible_kktBlock hA hpos
  rw [newtonStep_eq_iff (he.symm ▸ hi), he, kktBlock_apply, sqpResidual, Prod.ext_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg,
    map_sub (fderiv ℝ h z.1).adjoint, ← add_sub_assoc, neg_add, ← sub_eq_add_neg, sub_left_inj]
  exact ⟨fun h => ⟨h.stationarity, h.feasible⟩, fun h => ⟨h.1, h.2⟩⟩

/-- Surjectivity and kernel positivity determine both the primal step and multiplier. -/
theorem existsUnique_sqp (hf : ContDiffAt ℝ 2 f z.1) (hh : ContDiffAt ℝ 2 h z.1)
    (hA : Function.Surjective (fderiv ℝ h z.1))
    (hpos : ∀ u, fderiv ℝ h z.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h z u, u⟫) :
    ∃! y, SQPStep f h z y :=
  ⟨_, (sqp_eq_newton hf hh hA hpos).mpr rfl, fun _ hy => (sqp_eq_newton hf hh hA hpos |>.mp hy).symm⟩

/-! ## Local quadratic convergence -/

-- Test unit vectors jointly with the point: a direction either stays outside
-- the kernel or retains its strictly positive quadratic form.
private theorem eventually_sqp_regular (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1)
    (hpos : ∀ u, fderiv ℝ h p.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h p u, u⟫)
    (hJ : ContinuousAt (fderiv ℝ (sqpResidual f h)) p) :
    ∀ᶠ z in 𝓝 p, ContDiffAt ℝ 2 f z.1 ∧ ContDiffAt ℝ 2 h z.1 ∧
      ∀ u, fderiv ℝ h z.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h z u, u⟫ := by
  let J := fderiv ℝ (sqpResidual f h)
  have hs : ∀ᶠ z in 𝓝 p, ∀ u ∈ sphere (0 : E) 1,
      (J z (u, 0)).2 = 0 → 0 < ⟪(J z (u, 0)).1, u⟫ := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro u hu
    have hc : ContinuousAt (fun a : (E × F) × E => J a.1 (a.2, 0)) (p, u) :=
      (hJ.comp continuous_fst.continuousAt).clm_apply
        (continuous_snd.continuousAt.prodMk continuousAt_const)
    by_cases he : (J p (u, 0)).2 = 0
    · have ht : 0 < ⟪(J p (u, 0)).1, u⟫ := by
        simp only [J, (hasFDerivAt_sqpResidual hf hh).fderiv, kktBlock_apply, map_zero,
          add_zero] at he ⊢
        exact hpos u he (ne_zero_of_mem_sphere one_ne_zero ⟨u, hu⟩)
      exact (continuousAt_const.eventually_lt (hc.fst.inner continuous_snd.continuousAt) ht).mono
        fun _ ha _ => ha
    · exact (hc.snd.eventually_ne he).mono fun _ ha heq => (ha heq).elim
  filter_upwards [continuous_fst.continuousAt.eventually (hf.eventually (by simp)),
    continuous_fst.continuousAt.eventually (hh.eventually (by simp)), hs] with z hzf hzh hz
  refine ⟨hzf, hzh, fun u hu hne => ?_⟩
  have ht := hz _ (mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) hne))
  simp only [J, (hasFDerivAt_sqpResidual hzf hzh).fderiv, kktBlock_apply, map_zero, add_zero,
    map_smul, hu, smul_zero, real_inner_smul_left, real_inner_smul_right, true_implies] at ht
  exact pos_of_mul_pos_right (pos_of_mul_pos_right ht (by positivity)) (by positivity)

/-- A Lipschitz Jacobian near a regular root gives a ball of full SQP iterations.
At each iterate, the Newton step is the unique SQP update, its displacement
minimizes the QP, and the next error is at most a constant times the squared error. -/
theorem exists_sqp_convergence {s : Set (E × F)} {L : ℝ≥0}
    (hf : ContDiffAt ℝ 2 f p.1) (hh : ContDiffAt ℝ 2 h p.1) (hp : sqpResidual f h p = 0)
    (hA : Function.Surjective (fderiv ℝ h p.1))
    (hpos : ∀ u, fderiv ℝ h p.1 u = 0 → u ≠ 0 → 0 < ⟪sqpHessian f h p u, u⟫)
    (hs : s ∈ 𝓝 p) (hL : LipschitzOnWith L (fderiv ℝ (sqpResidual f h)) s) :
    ∃ r > 0, ∃ C : ℝ, ∀ z ∈ closedBall p r,
      let u := fun k => (newtonStep (sqpResidual f h))^[k] z
      (∀ k, u k ∈ closedBall p r ∧ SQPStep f h (u k) (u (k + 1)) ∧
        (∀ y, SQPStep f h (u k) y → y = u (k + 1)) ∧
        minimizers (quadraticObjective (sqpHessian f h (u k)) (-gradient f (u k).1))
          {d | fderiv ℝ h (u k).1 d = -h (u k).1} = {(u (k + 1)).1 - (u k).1} ∧
        dist (u (k + 1)) p ≤ C * dist (u k) p ^ 2) ∧ Tendsto u atTop (𝓝 p) := by
  have hi : (fderiv ℝ (sqpResidual f h) p).IsInvertible := by
    rw [(hasFDerivAt_sqpResidual hf hh).fderiv]
    exact isInvertible_kktBlock hA hpos
  have hreg := eventually_sqp_regular hf hh hpos (hL.continuousOn.continuousAt hs)
  obtain ⟨δ, hδ, hD⟩ := nhds_basis_closedBall.mem_iff.mp hreg
  obtain ⟨r, hB⟩ := exists_newtonBall (inter_mem hs (closedBall_mem_nhds p hδ)) hp hi
    (fun z hz => (hasFDerivAt_sqpResidual (z := z) (hD hz.2).1 (hD hz.2).2.1).differentiableAt)
    (hL.mono inter_subset_left)
  have sub : closedBall p (min r δ) ⊆ closedBall p r := closedBall_subset_closedBall (min_le_left _ _)
  let C := (‖(fderiv ℝ (sqpResidual f h) p).inverse‖ + 1) * (L : ℝ)
  have hN : NewtonBall (sqpResidual f h) p (min r δ) C :=
    ⟨lt_min hB.radius_pos hδ, hp, fun _ hz => hB.isInvertible (sub hz),
      fun _ hz => hB.dist_le_sq (sub hz), fun _ hz => hB.dist_le_half (sub hz)⟩
  refine ⟨_, hN.radius_pos, C, fun z hz => ?_⟩
  intro u
  refine ⟨fun k => ?_, hN.tendsto hz⟩
  have hk : u k ∈ closedBall p (min r δ) := hN.mapsTo.iterate k hz
  obtain ⟨hkf, hkh, hkpos⟩ := hD (closedBall_subset_closedBall (min_le_right _ _) hk)
  have hkA : Function.Surjective (fderiv ℝ h (u k).1) := by
    have hki := hN.isInvertible hk
    rw [(hasFDerivAt_sqpResidual hkf hkh).fderiv] at hki
    intro b
    obtain ⟨v, hv⟩ := hki.surjective (0, b)
    exact ⟨v.1, congrArg Prod.snd hv⟩
  have hstep : SQPStep f h (u k) (u (k + 1)) :=
    (sqp_eq_newton hkf hkh hkA hkpos).mpr (Function.iterate_succ_apply' _ _ _).symm
  exact ⟨hk, hstep, fun _ hy => (existsUnique_sqp hkf hkh hkA hkpos).unique hy hstep,
    hstep.minimizers hkf hkh hkpos, hN.dist_iterate_succ_le hz k⟩

end Optimlib
