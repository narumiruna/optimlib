/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Newton
public import Optimlib.Analysis.Descent
public import Optimlib.Problem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Newton's method with affine equalities

For a surjective equality map, strict positivity on its kernel suffices to solve
the block system. At a feasible point this gives the ordinary Newton step for the
restriction to the affine slice.
At an infeasible point Newton's method acts on the primal-dual residual, with the
usual maximum norm on the product. Convergence to a root and optimality of its
primal component have different assumptions.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {A : E →L[ℝ] F} {H : E →L[ℝ] E} {g d x : E} {w b : F} {f : E → ℝ}

/-- Saddle point operator for the Hessian `H` and equality map `A`. -/
noncomputable def kktBlock (A : E →L[ℝ] F) (H : E →L[ℝ] E) : E × F →L[ℝ] E × F :=
  let P := ContinuousLinearMap.fst ℝ E F
  let Q := ContinuousLinearMap.snd ℝ E F
  (H.comp P + A.adjoint.comp Q).prod (A.comp P)

@[simp] theorem kktBlock_apply (A : E →L[ℝ] F) (H : E →L[ℝ] E) (z : E × F) :
    kktBlock A H z = (H z.1 + A.adjoint z.2, A z.1) := rfl

/-- Strict positivity on the kernel rules out nonzero primal null directions.
Surjectivity then determines the multiplier. Symmetry is not needed here. -/
theorem isInvertible_kktBlock (hA : Function.Surjective A)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) : (kktBlock A H).IsInvertible := by
  have hi : Function.Injective (kktBlock A H).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, v⟩ h
    have he : H u + A.adjoint v = 0 := congrArg Prod.fst h
    have hu : A u = 0 := congrArg Prod.snd h
    have hu0 : u = 0 := by
      by_contra hn
      have hz : ⟪H u + A.adjoint v, u⟫ = 0 := by rw [he, inner_zero_left]
      rw [inner_add_left, A.adjoint_inner_left, hu, inner_zero_right, add_zero] at hz
      exact (hp u hu hn).ne' hz
    rw [hu0, map_zero, zero_add] at he
    refine Prod.ext hu0 ?_
    change v = 0
    apply ext_inner_left ℝ
    intro y
    obtain ⟨z, rfl⟩ := hA y
    rw [← A.adjoint_inner_right, he, inner_zero_right, inner_zero_right]
  exact ⟨ContinuousLinearEquiv.ofBijective (kktBlock A H) (LinearMap.ker_eq_bot.mpr hi)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hi)), rfl⟩

/-- Unique solvability for arbitrary stationarity and feasibility right-hand sides. -/
theorem existsUnique_kktBlock (hA : Function.Surjective A)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) (r : E × F) :
    ∃! z, kktBlock A H z = r := by
  have hi := isInvertible_kktBlock hA hp
  obtain ⟨z, hz⟩ := hi.surjective r
  exact ⟨z, hz, fun _ hy => hi.injective (hy.trans hz.symm)⟩

/-- Feasible-start Newton equations. Here `w` is the new multiplier, not its increment. -/
structure EqualityNewtonDirection (A : E →L[ℝ] F) (H : E →L[ℝ] E) (g d : E) (w : F) : Prop where
  stationarity : H d + A.adjoint w = -g
  tangent : A d = 0

theorem existsUnique_equalityNewtonDirection (hA : Function.Surjective A)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) (g : E) :
    ∃! z : E × F, EqualityNewtonDirection A H g z.1 z.2 := by
  obtain ⟨z, hz, hu⟩ := existsUnique_kktBlock hA hp (-g, 0)
  exact ⟨z, ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩,
    fun y hy => hu y (Prod.ext hy.stationarity hy.tangent)⟩

private theorem quadratic_slice_singleton {c p : E}
    (hs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫)
    (he : H p + A.adjoint w = c) (hf : A p = b) :
    minimizers (quadraticObjective H c) {y | A y = b} = {p} := by
  have hlt (y : E) (hy : A y = b) (hne : y ≠ p) :
      quadraticObjective H c p < quadraticObjective H c y := by
    have h := hp (y - p) (by rw [map_sub, hy, hf, sub_self]) (sub_ne_zero.mpr hne)
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hs y p,
      real_inner_comm (H p) y] at h
    unfold quadraticObjective
    rw [← he, inner_add_left, inner_add_left, A.adjoint_inner_left, A.adjoint_inner_left,
      hy, hf]
    linarith only [h]
  ext y
  rw [mem_singleton_iff]
  constructor
  · exact fun hy => by_contra fun hn => (hlt y hy.1 hn).not_ge (hy.2 hf)
  · rintro rfl
    refine ⟨hf, fun z hz => ?_⟩
    rcases eq_or_ne z y with rfl | hn
    · exact le_rfl
    · exact (hlt z hz hn).le

namespace EqualityNewtonDirection

theorem inner_eq_of_tangent (hd : EqualityNewtonDirection A H g d w)
    {u : E} (hu : A u = 0) : ⟪g, u⟫ = -⟪H d, u⟫ := by
  rw [← neg_eq_iff_eq_neg, ← inner_neg_left, ← hd.stationarity, inner_add_left,
    A.adjoint_inner_left, hu, inner_zero_right, add_zero]

theorem inner_eq (hd : EqualityNewtonDirection A H g d w) :
    ⟪g, d⟫ = -⟪H d, d⟫ := hd.inner_eq_of_tangent hd.tangent

/-- The directional derivative is strictly negative unless the direction vanishes. -/
theorem descent (hd : EqualityNewtonDirection A H g d w)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) (hne : d ≠ 0) : ⟪g, d⟫ < 0 := by
  rw [hd.inner_eq]
  exact neg_neg_of_pos (hp d hd.tangent hne)

/-- Every step preserves the equality, but need not stay in a smaller objective domain. -/
theorem feasible (hd : EqualityNewtonDirection A H g d w)
    (hx : A x = b) (α : ℝ) : A (x + α • d) = b := by
  rw [map_add, map_smul, hd.tangent, smul_zero, add_zero, hx]

/-- The tangent quadratic model, omitting the constant term, has unique minimizer `d`. -/
theorem minimizers_model (hd : EqualityNewtonDirection A H g d w)
    (hs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) :
    minimizers (fun u => ⟪g, u⟫ + 1 / 2 * ⟪H u, u⟫) {u | A u = 0} = {d} := by
  rw [← quadratic_slice_singleton hs hp hd.stationarity hd.tangent]
  congr 1
  funext u
  rw [quadraticObjective, inner_neg_left, sub_neg_eq_add, add_comm]

/-- One full step solves an equality-constrained quadratic, even when the Hessian
is singular off the tangent space. -/
theorem minimizers_quadraticObjective {c : E}
    (hd : EqualityNewtonDirection A H (gradient (quadraticObjective H c) x) d w)
    (hx : A x = b) (hs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) :
    minimizers (quadraticObjective H c) {y | A y = b} = {x + d} := by
  refine quadratic_slice_singleton (w := w) hs hp ?_ (by rw [map_add, hx, hd.tangent, add_zero])
  rw [map_add, add_assoc, hd.stationarity, (hasGradientAt_quadraticObjective hs c x).gradient]
  abel

/-- In coordinates `u ↦ x + u` on the affine slice, the primal direction is the
ordinary Newton step for the gradient at zero. The Hessian on the kernel is the
compression by the inclusion and its adjoint, not generally a restriction of `H`
as an endomorphism. -/
theorem newtonStep_restriction (hd : EqualityNewtonDirection A H (gradient f x) d w)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hH : HasFDerivAt (gradient f) H x)
    (hp : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪H u, u⟫) :
    newtonStep (gradient (fun u : LinearMap.ker A.toLinearMap => f (x + (u : E)))) 0 =
      ⟨d, hd.tangent⟩ := by
  let K := LinearMap.ker A.toLinearMap
  let J := K.subtypeL
  let φ := fun u : K => x + J u
  let B := J.adjoint.comp (H.comp J)
  have hφ (u : K) : HasFDerivAt φ J u := J.hasFDerivAt.const_add x
  have hzero : φ 0 = x := by simp [φ]
  have he : gradient (f ∘ φ) =ᶠ[𝓝 0] J.adjoint ∘ gradient f ∘ φ := by
    have ht : Tendsto φ (𝓝 0) (𝓝 x) := hzero ▸ (hφ 0).continuousAt
    filter_upwards [ht.eventually hf] with u hu
    apply ext_inner_right ℝ
    intro v
    rw [inner_gradient_left, (hu.hasFDerivAt.comp u (hφ u)).fderiv]
    exact (J.adjoint_inner_left v (gradient f (φ u))).trans inner_gradient_left |>.symm
  have hB : HasFDerivAt (gradient (f ∘ φ)) B 0 := by
    have h : HasFDerivAt (gradient f) H (φ 0) := by rwa [hzero]
    exact (J.adjoint.hasFDerivAt.comp 0 (h.comp 0 (hφ 0))).congr_of_eventuallyEq he
  have hi : B.IsInvertible := by
    apply isInvertible_of_inner_pos
    intro u hu
    change 0 < ⟪J.adjoint (H (J u)), u⟫
    rw [J.adjoint_inner_left]
    exact hp (J u) u.property (fun h => hu (Subtype.ext h))
  change newtonStep (gradient (f ∘ φ)) 0 = _
  apply (newtonStep_eq_iff (hB.fderiv.symm ▸ hi)).mpr
  rw [sub_zero, hB.fderiv, he.eq_of_nhds, Function.comp_apply, Function.comp_apply, hzero]
  apply ext_inner_right ℝ
  intro v
  change ⟪J.adjoint (H d), v⟫ = ⟪-J.adjoint (gradient f x), v⟫
  rw [J.adjoint_inner_left, inner_neg_left, J.adjoint_inner_left,
    hd.inner_eq_of_tangent (show A (J v) = 0 from v.property), neg_neg]

end EqualityNewtonDirection

/-! ## Infeasible starts -/

/-- Primal-dual residual, with the stationarity equation first. -/
noncomputable def kktResidual (A : E →L[ℝ] F) (b : F) (f : E → ℝ) (z : E × F) : E × F :=
  (gradient f z.1 + A.adjoint z.2, A z.1 - b)

variable {z p : E × F} {s : Set E} {L : ℝ≥0}

/-- The residual Jacobian only depends on the primal component. -/
theorem hasFDerivAt_kktResidual (A : E →L[ℝ] F) (b : F)
    (hH : HasFDerivAt (gradient f) H z.1) :
    HasFDerivAt (kktResidual A b f) (kktBlock A H) z := by
  let P := ContinuousLinearMap.fst ℝ E F
  let Q := ContinuousLinearMap.snd ℝ E F
  exact ((hH.comp z P.hasFDerivAt).fun_add (A.adjoint.comp Q).hasFDerivAt).prodMk
    ((A.comp P).hasFDerivAt.sub_const b)

/-- The full update solves the Newton equations written in terms of the primal
increment and the **updated** multiplier. This holds even at an infeasible start. -/
theorem newtonStep_kktResidual_eq_iff (b : F) (hH : HasFDerivAt (gradient f) H z.1)
    (hi : (kktBlock A H).IsInvertible) {y : E × F} :
    newtonStep (kktResidual A b f) z = y ↔
      H (y.1 - z.1) + A.adjoint y.2 = -gradient f z.1 ∧ A y.1 = b := by
  have he := (hasFDerivAt_kktResidual A b hH).fderiv
  rw [newtonStep_eq_iff (he.symm ▸ hi), he, kktBlock_apply, kktResidual]
  rw [Prod.ext_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg, map_sub,
    ← add_sub_assoc, neg_add, neg_sub, ← sub_eq_add_neg, sub_left_inj]

/-- Full Newton steps restore the affine equality in one iteration. -/
theorem newtonStep_kktResidual_feasible (b : F) (hH : HasFDerivAt (gradient f) H z.1)
    (hi : (kktBlock A H).IsInvertible) : A (newtonStep (kktResidual A b f) z).1 = b :=
  ((newtonStep_kktResidual_eq_iff b hH hi).mp rfl).2

/-- A damped update scales the equality residual by exactly `1 - α`. -/
theorem kktResidual_affine_step (b : F) (hH : HasFDerivAt (gradient f) H z.1)
    (hi : (kktBlock A H).IsInvertible) (α : ℝ) :
    let y := newtonStep (kktResidual A b f) z
    (kktResidual A b f (z + α • (y - z))).2 = (1 - α) • (kktResidual A b f z).2 := by
  intro y
  have hy : A y.1 = b := newtonStep_kktResidual_feasible b hH hi
  change A (z.1 + α • (y.1 - z.1)) - b = (1 - α) • (A z.1 - b)
  rw [map_add, map_smul, map_sub, hy, sub_smul, one_smul, smul_sub, smul_sub]
  abel

/-- At a feasible start the residual step recovers the feasible-start equations:
`w = ν + Δν`, whereas the first component is a displacement. -/
theorem newtonStep_kktResidual_direction (hz : A z.1 = b)
    (hH : HasFDerivAt (gradient f) H z.1) (hi : (kktBlock A H).IsInvertible) :
    let Δ := newtonStep (kktResidual A b f) z - z
    EqualityNewtonDirection A H (gradient f z.1) Δ.1 (z.2 + Δ.2) := by
  obtain ⟨he, hf⟩ := (newtonStep_kktResidual_eq_iff b hH hi).mp rfl
  constructor
  · simpa only [Prod.snd_sub, add_sub_cancel, add_sub_cancel_right, Prod.fst_sub] using he
  · rw [Prod.fst_sub, map_sub, hf, hz, sub_self]

/-! ## Local convergence and global optimality -/

/-- In the maximum product norm, the changing Hessian block costs no extra factor. -/
theorem lipschitzOnWith_fderiv_kktResidual (A : E →L[ℝ] F) (b : F)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ (gradient f) x)
    (hL : LipschitzOnWith L (fderiv ℝ (gradient f)) s) :
    LipschitzOnWith L (fderiv ℝ (kktResidual A b f)) {z | z.1 ∈ s} := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  rw [dist_eq_norm, dist_eq_norm, (hasFDerivAt_kktResidual A b (z := u)
    (hd u.1 hu).hasFDerivAt).fderiv, (hasFDerivAt_kktResidual A b (z := v)
    (hd v.1 hv).hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro y
  let D := fderiv ℝ (gradient f) u.1 - fderiv ℝ (gradient f) v.1
  have he : (kktBlock A (fderiv ℝ (gradient f) u.1) - kktBlock A (fderiv ℝ (gradient f) v.1)) y =
      (D y.1, (0 : F)) := Prod.ext (add_sub_add_right_eq_sub _ _ _) (sub_self _)
  rw [he, Prod.norm_def]
  simp only [norm_zero, max_eq_left (norm_nonneg _)]
  have hD : ‖D‖ ≤ (L : ℝ) * ‖u - v‖ := (hL.norm_sub_le hu hv).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (u - v)) L.coe_nonneg)
  exact (D.le_opNorm y.1).trans (mul_le_mul hD (norm_fst_le y) (norm_nonneg _)
    (by positivity))

/-- An invertible block at the root suffices even without convexity or a definite
Hessian. The neighborhood assumptions concern only the primal coordinates. -/
theorem exists_newtonBall_kktResidual (hs : s ∈ 𝓝 p.1) (hp : kktResidual A b f p = 0)
    (hi : (kktBlock A (fderiv ℝ (gradient f) p.1)).IsInvertible)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ (gradient f) x)
    (hL : LipschitzOnWith L (fderiv ℝ (gradient f)) s) :
    ∃ r, NewtonBall (kktResidual A b f) p r
      ((‖(kktBlock A (fderiv ℝ (gradient f) p.1)).inverse‖ + 1) * (L : ℝ)) := by
  have he := (hasFDerivAt_kktResidual A b (z := p) (hd _ (mem_of_mem_nhds hs)).hasFDerivAt).fderiv
  rw [← he]
  exact exists_newtonBall (s := {z | z.1 ∈ s}) (continuous_fst.continuousAt hs) hp
    (he.symm ▸ hi) (fun z hz => (hasFDerivAt_kktResidual A b (z := z)
      (hd _ hz).hasFDerivAt).differentiableAt) (lipschitzOnWith_fderiv_kktResidual A b hd hL)

/-- Under the kernel condition, every sufficiently close start stays in the ball
and converges to the given root with a uniform quadratic error recursion. -/
theorem exists_kktResidual_convergence (hs : s ∈ 𝓝 p.1) (hp : kktResidual A b f p = 0)
    (hA : Function.Surjective A)
    (hpos : ∀ u, A u = 0 → u ≠ 0 → 0 < ⟪fderiv ℝ (gradient f) p.1 u, u⟫)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ (gradient f) x)
    (hL : LipschitzOnWith L (fderiv ℝ (gradient f)) s) :
    ∃ r > 0, ∃ C : ℝ, ∀ z ∈ closedBall p r,
      let u := fun k => (newtonStep (kktResidual A b f))^[k] z
      (∀ k, u k ∈ closedBall p r ∧ (fderiv ℝ (kktResidual A b f) (u k)).IsInvertible ∧
        dist (u (k + 1)) p ≤ C * dist (u k) p ^ 2) ∧ Tendsto u atTop (𝓝 p) := by
  obtain ⟨r, h⟩ := exists_newtonBall_kktResidual hs hp (isInvertible_kktBlock hA hpos) hd hL
  exact ⟨r, h.radius_pos, _, fun _ hz => ⟨fun k => ⟨h.mapsTo.iterate k hz,
    h.isInvertible_iterate hz k, h.dist_iterate_succ_le hz k⟩, h.tendsto hz⟩⟩

/-- Convexity on the domain turns a KKT root there into a global solution.
Differentiability at the root rules out spurious totalized gradients. -/
theorem mem_minimizers_of_kktResidual_eq_zero (hp : kktResidual A b f p = 0)
    (hc : ConvexOn ℝ s f) (hs : p.1 ∈ s) (hd : DifferentiableAt ℝ f p.1) :
    p.1 ∈ minimizers f {y | y ∈ s ∧ A y = b} := by
  have he : gradient f p.1 + A.adjoint p.2 = 0 := congrArg Prod.fst hp
  have hf : A p.1 = b := sub_eq_zero.mp (congrArg Prod.snd hp)
  refine ⟨⟨hs, hf⟩, fun y hy => ?_⟩
  have h := add_inner_gradient_le_of_convexOn hc hs hy.1 hd
  rwa [eq_neg_of_add_eq_zero_left he, inner_neg_left, A.adjoint_inner_left, map_sub, hy.2,
    hf, sub_self, inner_zero_right, neg_zero, add_zero] at h

end Optimlib
