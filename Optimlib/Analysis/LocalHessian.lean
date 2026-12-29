/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Local Hessian geometry

Use the ambient inner product to represent the gradient and its derivative. The local
norm needs no new type class instance. The two third-derivative conditions are stated
directly on the Hessian, so explicit formulas can be checked along real lines.
Neither condition includes positive definiteness or containment of a Dikin ball.
-/

@[expose] public section

set_option autoImplicit false

open Set Filter Topology AffineMap
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Local length for a Hessian operator. -/
noncomputable def localNorm (A : E →L[ℝ] E) (u : E) : ℝ := Real.sqrt ⟪A u, u⟫

/-- Strict positivity on nonzero directions. -/
def HessianPosOn (D : Set E) (H : E → E →L[ℝ] E) : Prop :=
  ∀ x ∈ D, ∀ u : E, u ≠ 0 → 0 < ⟪H x u, u⟫

/-- Each open unit ball for the local norm stays in the domain. -/
def DikinOn (D : Set E) (H : E → E →L[ℝ] E) : Prop :=
  ∀ x ∈ D, ∀ d : E, localNorm (H x) d < 1 → x + d ∈ D

/-- A symmetric positive semidefinite derivative of the gradient on an open convex set. -/
structure HasLocalHessian [FiniteDimensional ℝ E] (D : Set E) (f : E → ℝ)
    (H : E → E →L[ℝ] E) : Prop where
  isOpen : IsOpen D
  convex : Convex ℝ D
  smooth : ContDiffOn ℝ 3 f D
  hasFDerivAt : ∀ x ∈ D, HasFDerivAt (gradient f) (H x) x
  symm : ∀ x ∈ D, ∀ u v : E, ⟪H x u, v⟫ = ⟪u, H x v⟫
  nonneg : ∀ x ∈ D, ∀ u : E, 0 ≤ ⟪H x u, u⟫

/-- Mixed third-derivative estimate, used for Hessian comparison. -/
def MixedSelfConcordantOn (D : Set E) (H : E → E →L[ℝ] E) : Prop :=
  ∀ x ∈ D, ∀ d u : E, ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => ⟪H (x + t • d) u, u⟫) a 0 ∧
    |a| ≤ 2 * localNorm (H x) d * localNorm (H x) u ^ 2

/-- Standard diagonal third-derivative estimate. -/
def SelfConcordantOn (D : Set E) (H : E → E →L[ℝ] E) : Prop :=
  ∀ x ∈ D, ∀ d : E, ∃ a : ℝ,
    HasDerivAt (fun t : ℝ => ⟪H (x + t • d) d, d⟫) a 0 ∧
    |a| ≤ 2 * localNorm (H x) d ^ 3

variable {D : Set E} {H : E → E →L[ℝ] E} {f : E → ℝ} {x d : E}

theorem MixedSelfConcordantOn.diagonal (hm : MixedSelfConcordantOn D H) :
    SelfConcordantOn D H := by
  intro x hx d
  obtain ⟨a, ha, hb⟩ := hm x hx d d
  exact ⟨a, ha, hb.trans_eq (by ring)⟩

theorem localNorm_nonneg (A : E →L[ℝ] E) (u : E) : 0 ≤ localNorm A u :=
  Real.sqrt_nonneg _

theorem localNorm_smul (A : E →L[ℝ] E) (t : ℝ) (u : E) :
    localNorm A (t • u) = |t| * localNorm A u := by
  unfold localNorm
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs]

@[simp] theorem localNorm_zero (A : E →L[ℝ] E) : localNorm A 0 = 0 := by
  simp [localNorm]

theorem HessianPosOn.localNorm_pos (hp : HessianPosOn D H) (hx : x ∈ D) (hd : d ≠ 0) :
    0 < localNorm (H x) d :=
  Real.sqrt_pos_of_pos (hp x hx d hd)

namespace HasLocalHessian

variable [FiniteDimensional ℝ E]
variable (hf : HasLocalHessian D f H)
include hf

theorem hasGradientAt (hx : x ∈ D) : HasGradientAt f (gradient f x) x :=
  ((hf.smooth.contDiffAt (hf.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasGradientAt

theorem localNorm_sq (hx : x ∈ D) (u : E) : localNorm (H x) u ^ 2 = ⟪H x u, u⟫ :=
  Real.sq_sqrt (hf.nonneg x hx u)

/-- The semidefinite Hessian gives convexity, without a strict positivity assumption. -/
theorem convexOn : ConvexOn ℝ D f := by
  refine ⟨hf.convex, ?_⟩
  intro x hx y hy a b ha hb hab
  let l : ℝ → E := lineMap x y
  have hl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : l t ∈ D :=
    hf.convex.segment_subset hx hy (lineMap_mem_segment ℝ x y ht)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (f ∘ l) ⟪gradient f (l t), y - x⟫ t :=
    (hf.hasGradientAt (hl t ht)).hasFDerivAt.comp_hasDerivAt t hasDerivAt_lineMap
  have hc : ConvexOn ℝ (Icc (0 : ℝ) 1) (f ∘ l) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun t => ⟪gradient f (l t), y - x⟫)
      (f'' := fun t => ⟪H (l t) (y - x), y - x⟫) (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
      (fun t ht => hf.nonneg _ (hl t (interior_subset ht)) _)
    intro t ht
    have hg := (hf.hasFDerivAt _ (hl t (interior_subset ht))).comp_hasDerivAt
      t (hasDerivAt_lineMap (a := x) (b := y))
    simpa only [inner_zero_right, zero_add, Function.comp_def, l] using
      (hg.inner ℝ (hasDerivAt_const t (y - x))).hasDerivWithinAt (s := interior (Icc 0 1))
  have h := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) ha hb hab
  simpa [l, lineMap_apply_module, show 1 - b = a by linarith] using h

theorem cauchy_schwarz (hx : x ∈ D) (u v : E) :
    |⟪H x u, v⟫| ≤ localNorm (H x) u * localNorm (H x) v := by
  have h : ∀ t : ℝ, 0 ≤ ⟪H x u, u⟫ * (t * t) + (2 * ⟪H x u, v⟫) * t + ⟪H x v, v⟫ := by
    intro t
    refine (hf.nonneg x hx (t • u + v)).trans_eq ?_
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, hf.symm x hx v u, real_inner_comm v]
    ring
  have hdis := discrim_le_zero h
  unfold discrim at hdis
  rw [localNorm, localNorm, ← Real.sqrt_mul (hf.nonneg x hx u), Real.le_sqrt
    (abs_nonneg _) (mul_nonneg (hf.nonneg x hx u) (hf.nonneg x hx v)), sq_abs]
  linarith only [hdis]

theorem localNorm_add_le (hx : x ∈ D) (u v : E) :
    localNorm (H x) (u + v) ≤ localNorm (H x) u + localNorm (H x) v := by
  refine le_of_sq_le_sq ?_ (add_nonneg (localNorm_nonneg _ _) (localNorm_nonneg _ _))
  rw [hf.localNorm_sq hx, map_add, inner_add_left, inner_add_right, inner_add_right,
    hf.symm x hx v u, real_inner_comm (H x u), add_sq, hf.localNorm_sq hx, hf.localNorm_sq hx]
  linarith only [(le_abs_self _).trans (hf.cauchy_schwarz hx u v)]

/-- The local dual norm of the functional represented by the Hessian applied to `d`.
The least bound is required to be nonnegative, including in dimension zero. -/
theorem dual_bound_iff (hx : x ∈ D) {c : ℝ} (hc : 0 ≤ c) :
    (∀ u, |⟪H x d, u⟫| ≤ c * localNorm (H x) u) ↔ localNorm (H x) d ≤ c := by
  constructor
  · intro h
    by_cases he : localNorm (H x) d = 0
    · rwa [he]
    have hd := h d
    rw [abs_of_nonneg (hf.nonneg _ hx d), ← hf.localNorm_sq hx, sq] at hd
    exact le_of_mul_le_mul_right hd (lt_of_le_of_ne (localNorm_nonneg _ _) (Ne.symm he))
  · exact fun h u => (hf.cauchy_schwarz hx d u).trans
      (mul_le_mul_of_nonneg_right h (localNorm_nonneg _ _))

/-- Every linear functional has a Hessian representative at a positive definite point.
Its local length is the least nonnegative dual bound, also in dimension zero. -/
theorem exists_dual_norm (hx : x ∈ D) (hp : ∀ u : E, u ≠ 0 → 0 < ⟪H x u, u⟫)
    (ℓ : E →L[ℝ] ℝ) : ∃ d : E, (∀ u, ℓ u = ⟪H x d, u⟫) ∧
      IsLeast {c : ℝ | 0 ≤ c ∧ ∀ u, |ℓ u| ≤ c * localNorm (H x) u} (localNorm (H x) d) := by
  have hi : Function.Injective (H x).toLinearMap := by
    intro u v huv
    change H x u = H x v at huv
    by_contra hne
    have h := hp (u - v) (sub_ne_zero.mpr hne)
    rw [map_sub, huv, sub_self, inner_zero_left] at h
    exact lt_irrefl _ h
  obtain ⟨d, hd⟩ := LinearMap.surjective_of_injective hi ((InnerProductSpace.toDual ℝ E).symm ℓ)
  have he : ∀ u, ℓ u = ⟪H x d, u⟫ := by
    intro u
    change H x d = _ at hd
    rw [hd, ← InnerProductSpace.toDual_apply_apply, LinearIsometryEquiv.apply_symm_apply]
  refine ⟨d, he, ⟨localNorm_nonneg _ _, fun u => ?_⟩, ?_⟩
  · rw [he]
    exact hf.cauchy_schwarz hx d u
  · intro c hc
    apply (hf.dual_bound_iff hx hc.1).mp
    intro u
    rw [← he]
    exact hc.2 u

theorem gradient_add_linear (hx : x ∈ D) (c : E) :
    gradient (fun z => ⟪c, z⟫ + f z) x = c + gradient f x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt, map_add]
  exact ((InnerProductSpace.toDual ℝ E c).hasFDerivAt).fun_add (hf.hasGradientAt hx).hasFDerivAt

theorem add_linear (c : E) : HasLocalHessian D (fun x => ⟪c, x⟫ + f x) H := by
  refine ⟨hf.isOpen, hf.convex, ((InnerProductSpace.toDual ℝ E c).contDiff.contDiffOn.add
    hf.smooth), ?_, hf.symm, hf.nonneg⟩
  intro x hx
  apply ((hf.hasFDerivAt x hx).const_add c).congr_of_eventuallyEq
  filter_upwards [hf.isOpen.mem_nhds hx] with y hy using hf.gradient_add_linear hy c

end HasLocalHessian

section HessianCalculus

variable [FiniteDimensional ℝ E] {g : E → ℝ} {K : E → E →L[ℝ] E}
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Pull the Hessian back along the affine map `x ↦ A x + b`. -/
noncomputable def pullHessian (H : E → E →L[ℝ] E) (A : F →L[ℝ] E) (b : E)
    (x : F) : F →L[ℝ] F := A.adjoint.comp ((H (A x + b)).comp A)

theorem pullHessian_inner (H : E → E →L[ℝ] E) (A : F →L[ℝ] E) (b : E) (x u v : F) :
    ⟪pullHessian H A b x u, v⟫ = ⟪H (A x + b) (A u), A v⟫ :=
  A.adjoint_inner_left _ _

/-- Strict positivity is preserved for injective linear parts. -/
theorem HessianPosOn.pull (hp : HessianPosOn D H) (A : F →L[ℝ] E) (b : E)
    (ha : Function.Injective A) :
    HessianPosOn {x | A x + b ∈ D} (pullHessian H A b) := by
  intro x hx u hu
  rw [pullHessian_inner]
  exact hp _ hx _ (fun he => hu (ha (he.trans (map_zero A).symm)))

namespace HasLocalHessian

variable (hf : HasLocalHessian D f H)
include hf

/-- Restricting the domain preserves the Hessian but need not preserve Dikin containment. -/
theorem restrict {S : Set E} (hs : S ⊆ D) (ho : IsOpen S) (hc : Convex ℝ S) :
    HasLocalHessian S f H :=
  ⟨ho, hc, hf.smooth.mono hs, fun x hx => hf.hasFDerivAt x (hs hx),
    fun x hx => hf.symm x (hs hx), fun x hx => hf.nonneg x (hs hx)⟩

/-- The Hessian form is the iterated Fréchet derivative, in the order of its arguments. -/
theorem fderiv_two (hx : x ∈ D) (u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = ⟪H x u, v⟫ := by
  have he : fderiv ℝ f = (InnerProductSpace.toDual ℝ E) ∘ gradient f := by
    ext y z
    exact inner_gradient_left.symm
  rw [he, ((InnerProductSpace.toDual ℝ E).hasFDerivAt.comp x (hf.hasFDerivAt x hx)).fderiv]
  rfl

/-- Differentiating the Hessian quadratic form along `d` evaluates `D³f(x)[d,u,u]`. -/
theorem hasDerivAt_form (hx : x ∈ D) (d u : E) :
    HasDerivAt (fun t : ℝ => ⟪H (x + t • d) u, u⟫)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x d u u) 0 := by
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  have hc := (hf.smooth.contDiffAt (hf.isOpen.mem_nhds hx)).fderiv_right (m := 2) (by norm_num)
  have hd := ((hc.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h := hd.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hu := hasDerivAt_const (0 : ℝ) u
  have h' : HasDerivAt (fun t : ℝ => fderiv ℝ (fderiv ℝ f) (x + t • d) u u)
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x d u u) 0 := by
    simpa only [Function.comp_def, map_zero, add_zero] using (h.clm_apply hu).clm_apply hu
  apply h'.congr_of_eventuallyEq
  have hh : ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ D :=
    hl.continuousAt (hf.isOpen.mem_nhds (by simpa using hx))
  filter_upwards [hh] with t ht using (hf.fderiv_two ht u u).symm

/-- The mixed condition in terms of the third Fréchet derivative. -/
theorem mixed_iff : MixedSelfConcordantOn D H ↔
    ∀ x ∈ D, ∀ d u : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x d u u| ≤
      2 * localNorm (H x) d * localNorm (H x) u ^ 2 := by
  constructor
  · intro hm x hx d u
    obtain ⟨_, ha, hb⟩ := hm x hx d u
    rwa [(hf.hasDerivAt_form hx d u).unique ha]
  · exact fun h x hx d u => ⟨_, hf.hasDerivAt_form hx d u, h x hx d u⟩

/-- Only the diagonal values of the third Fréchet derivative enter the standard condition. -/
theorem diagonal_iff : SelfConcordantOn D H ↔
    ∀ x ∈ D, ∀ d : E, |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x d d d| ≤
      2 * localNorm (H x) d ^ 3 := by
  constructor
  · intro hs x hx d
    obtain ⟨_, ha, hb⟩ := hs x hx d
    rwa [(hf.hasDerivAt_form hx d d).unique ha]
  · exact fun h x hx d => ⟨_, hf.hasDerivAt_form hx d d, h x hx d⟩

theorem add (hg : HasLocalHessian D g K) : HasLocalHessian D (f + g) (H + K) := by
  refine ⟨hf.isOpen, hf.convex, hf.smooth.add hg.smooth, ?_, ?_, ?_⟩
  · intro x hx
    apply ((hf.hasFDerivAt x hx).add (hg.hasFDerivAt x hx)).congr_of_eventuallyEq
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, Pi.add_apply, map_add]
    exact (hf.hasGradientAt hy).hasFDerivAt.add (hg.hasGradientAt hy).hasFDerivAt
  · intro x hx u v
    change ⟪H x u + K x u, v⟫ = ⟪u, H x v + K x v⟫
    rw [inner_add_left, inner_add_right, hf.symm x hx, hg.symm x hx]
  · intro x hx u
    change 0 ≤ ⟪H x u + K x u, u⟫
    rw [inner_add_left]
    exact add_nonneg (hf.nonneg _ hx _) (hg.nonneg _ hx _)

theorem smul {c : ℝ} (hc : 0 ≤ c) : HasLocalHessian D (c • f) (c • H) := by
  refine ⟨hf.isOpen, hf.convex, hf.smooth.const_smul c, ?_, ?_, ?_⟩
  · intro x hx
    apply ((hf.hasFDerivAt x hx).const_smul c).congr_of_eventuallyEq
    filter_upwards [hf.isOpen.mem_nhds hx] with y hy
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, Pi.smul_apply, map_smul]
    exact (hf.hasGradientAt hy).hasFDerivAt.const_smul c
  · intro x hx u v
    change ⟪c • H x u, v⟫ = ⟪u, c • H x v⟫
    rw [real_inner_smul_left, real_inner_smul_right, hf.symm x hx]
  · intro x hx u
    change 0 ≤ ⟪c • H x u, u⟫
    rw [real_inner_smul_left]
    exact mul_nonneg hc (hf.nonneg _ hx _)

theorem pull (A : F →L[ℝ] E) (b : E) :
    HasLocalHessian {x | A x + b ∈ D} (fun x => f (A x + b)) (pullHessian H A b) := by
  have ho : IsOpen {x | A x + b ∈ D} := hf.isOpen.preimage (A.continuous.add continuous_const)
  refine ⟨ho, ?_, hf.smooth.comp (A.contDiff.contDiffOn.add contDiffOn_const) (fun _ h => h),
    ?_, ?_, ?_⟩
  · intro x hx y hy a c ha hc hac
    change A (a • x + c • y) + b ∈ D
    rw [map_add, map_smul, map_smul, ← one_smul ℝ b, ← hac, add_smul, add_add_add_comm]
    simpa only [smul_add] using hf.convex hx hy ha hc hac
  · intro x hx
    have hd := (hf.hasFDerivAt _ hx).comp x (A.hasFDerivAt.add_const b)
    apply (A.adjoint.hasFDerivAt.comp x hd).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hx] with y hy
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hf.hasGradientAt hy).hasFDerivAt.comp y (A.hasFDerivAt.add_const b)).congr_fderiv ?_
    ext u
    exact (A.adjoint_inner_left _ _).symm
  · intro x hx u v
    rw [pullHessian_inner, hf.symm _ hx]
    exact (A.adjoint_inner_right _ _).symm
  · intro x hx u
    rw [pullHessian_inner]
    exact hf.nonneg _ hx _

end HasLocalHessian

end HessianCalculus

section Bounds

variable {K : E → E →L[ℝ] E} {u : E}

-- A common single-line statement avoids using a diagonal bound in a mixed direction.
private def LineBound (H : E → E →L[ℝ] E) (x d u : E) : Prop :=
  ∃ a : ℝ, HasDerivAt (fun t : ℝ => ⟪H (x + t • d) u, u⟫) a 0 ∧
    |a| ≤ 2 * localNorm (H x) d * localNorm (H x) u ^ 2

private theorem diagonal_iff : SelfConcordantOn D H ↔ ∀ x ∈ D, ∀ d, LineBound H x d d := by
  simp only [SelfConcordantOn, LineBound, mul_assoc, ← pow_succ', show 2 + 1 = 3 by rfl]

private theorem LineBound.smul (h : LineBound H x d u) {c : ℝ} (hc : 1 ≤ c) :
    LineBound (c • H) x d u := by
  obtain ⟨a, ha, hb⟩ := h
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  have he (v : E) : localNorm ((c • H) x) v = Real.sqrt c * localNorm (H x) v := by
    change Real.sqrt ⟪c • H x v, v⟫ = _
    rw [real_inner_smul_left, Real.sqrt_mul hc₀]
    rfl
  refine ⟨c * a, ?_, ?_⟩
  · change HasDerivAt (fun t : ℝ => ⟪c • H (x + t • d) u, u⟫) _ _
    simp only [real_inner_smul_left]
    exact ha.const_mul c
  · rw [abs_mul, abs_of_nonneg hc₀, he, he, mul_pow, Real.sq_sqrt hc₀]
    refine (mul_le_mul_of_nonneg_left hb hc₀).trans ?_
    have hs := mul_le_mul_of_nonneg_right (Real.one_le_sqrt.mpr hc) (localNorm_nonneg (H x) d)
    rw [one_mul] at hs
    calc
      _ = 2 * localNorm (H x) d * (c * localNorm (H x) u ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_nonneg hc₀ (sq_nonneg _))

theorem MixedSelfConcordantOn.smul (hm : MixedSelfConcordantOn D H) {c : ℝ} (hc : 1 ≤ c) :
    MixedSelfConcordantOn D (c • H) :=
  fun x hx d u => LineBound.smul (hm x hx d u) hc

theorem SelfConcordantOn.smul (hs : SelfConcordantOn D H) {c : ℝ} (hc : 1 ≤ c) :
    SelfConcordantOn D (c • H) :=
  diagonal_iff.mpr fun x hx d => (diagonal_iff.mp hs x hx d).smul hc

variable [FiniteDimensional ℝ E] {g : E → ℝ}

private theorem LineBound.add (h : LineBound H x d u) (k : LineBound K x d u)
    (hf : HasLocalHessian D f H) (hg : HasLocalHessian D g K) (hx : x ∈ D) :
    LineBound (H + K) x d u := by
  obtain ⟨a, ha, hb⟩ := h
  obtain ⟨b, hc, he⟩ := k
  refine ⟨a + b, ?_, ?_⟩
  · change HasDerivAt (fun t : ℝ => ⟪H (x + t • d) u + K (x + t • d) u, u⟫) _ _
    simp only [inner_add_left]
    exact ha.fun_add hc
  · have hn : localNorm ((H + K) x) d = Real.sqrt (⟪H x d, d⟫ + ⟪K x d, d⟫) := by
      change Real.sqrt ⟪H x d + K x d, d⟫ = _
      rw [inner_add_left]
    have h₁ : localNorm (H x) d ≤ localNorm ((H + K) x) d := by
      rw [hn]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (hg.nonneg _ hx _))
    have h₂ : localNorm (K x) d ≤ localNorm ((H + K) x) d := by
      rw [hn]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (hf.nonneg _ hx _))
    have hu : localNorm ((H + K) x) u ^ 2 = localNorm (H x) u ^ 2 + localNorm (K x) u ^ 2 := by
      rw [(hf.add hg).localNorm_sq hx, hf.localNorm_sq hx, hg.localNorm_sq hx]
      exact inner_add_left (H x u) (K x u) u
    rw [hu, mul_add]
    exact (abs_add_le a b).trans (add_le_add
      (hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num))
        (sq_nonneg _)))
      (he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num))
        (sq_nonneg _))))

theorem MixedSelfConcordantOn.add (hm : MixedSelfConcordantOn D H)
    (hk : MixedSelfConcordantOn D K) (hf : HasLocalHessian D f H) (hg : HasLocalHessian D g K) :
    MixedSelfConcordantOn D (H + K) :=
  fun x hx d u => LineBound.add (hm x hx d u) (hk x hx d u) hf hg hx

theorem SelfConcordantOn.add (hs : SelfConcordantOn D H) (hk : SelfConcordantOn D K)
    (hf : HasLocalHessian D f H) (hg : HasLocalHessian D g K) :
    SelfConcordantOn D (H + K) :=
  diagonal_iff.mpr fun x hx d => (diagonal_iff.mp hs x hx d).add
    (diagonal_iff.mp hk x hx d) hf hg hx

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private theorem LineBound.pull (A : F →L[ℝ] E) (b : E) {x d u : F}
    (h : LineBound H (A x + b) (A d) (A u)) : LineBound (pullHessian H A b) x d u := by
  unfold LineBound localNorm
  simp only [pullHessian_inner, map_add, map_smul, add_right_comm (A x) _ b]
  exact h

theorem MixedSelfConcordantOn.pull (hm : MixedSelfConcordantOn D H) (A : F →L[ℝ] E) (b : E) :
    MixedSelfConcordantOn {x | A x + b ∈ D} (pullHessian H A b) :=
  fun _ hx _ _ => LineBound.pull A b (hm _ hx _ _)

theorem SelfConcordantOn.pull (hs : SelfConcordantOn D H) (A : F →L[ℝ] E) (b : E) :
    SelfConcordantOn {x | A x + b ∈ D} (pullHessian H A b) :=
  diagonal_iff.mpr fun _ hx _ => LineBound.pull A b (diagonal_iff.mp hs _ hx _)

end Bounds

end Optimlib
