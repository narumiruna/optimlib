/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.TangentCone.Deriv

/-!
# Constraint qualifications for smooth nonlinear programs

The constraints are `g i x ≤ 0` and `h j x = 0`. Multipliers for inequalities are
nonnegative. The gradient conditions below are algebraic; applications to optimality
require differentiability separately.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {X ι κ : Type*}

/-- Points satisfying every inequality and equality. -/
def feasibleSet (g : ι → X → ℝ) (h : κ → X → ℝ) : Set X :=
  {x | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0}

/-- Indices of inequalities tight at `x`. -/
def activeSet (g : ι → X → ℝ) (x : X) : Set ι := {i | g i x = 0}

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Directions satisfying the linearized equalities and active inequalities. -/
def linearizedCone (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Set X :=
  {d | (∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ ≤ 0) ∧
    ∀ j, ⟪gradient (h j) x, d⟫ = 0}

/-- Linear independence constraint qualification, with indices retained so that
repeated active constraints count separately. -/
def LICQ (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Prop :=
  LinearIndependent ℝ (Sum.elim (fun i : activeSet g x => gradient (g i) x)
    (fun j => gradient (h j) x))

/-- Mangasarian–Fromovitz constraint qualification: the equality derivative is onto
and some direction in its kernel strictly decreases every active inequality. -/
def MFCQ (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Prop :=
  Function.Surjective (fun d : X => fun j => ⟪gradient (h j) x, d⟫) ∧
    ∃ d : X, (∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ < 0) ∧
      ∀ j, ⟪gradient (h j) x, d⟫ = 0

/-- The Karush–Kuhn–Tucker conditions for minimization with inequality multipliers `μ`
and unrestricted equality multipliers `ν`. -/
structure KKT [Fintype ι] [Fintype κ] (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ)
    (x : X) (μ : ι → ℝ) (ν : κ → ℝ) : Prop where
  feasible : x ∈ feasibleSet g h
  nonneg : ∀ i, 0 ≤ μ i
  complementary : ∀ i, μ i * g i x = 0
  stationarity : gradient f x + ∑ i, μ i • gradient (g i) x + ∑ j, ν j • gradient (h j) x = 0

variable {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

private theorem exists_inner_eq {v : ι → X} (hv : LinearIndependent ℝ v) (a : ι → ℝ) :
    ∃ d : X, ∀ i, ⟪v i, d⟫ = a i := by
  let b := Module.Basis.span hv
  obtain ⟨l, hl⟩ := (b.constr ℝ a).exists_extend
  refine ⟨(InnerProductSpace.toDual ℝ X).symm l.toContinuousLinearMap, fun i => ?_⟩
  rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hi := LinearMap.congr_fun hl (b i)
  rw [b.constr_basis, show b i = _ from Module.Basis.span_apply hv i] at hi
  exact hi

/-- LICQ lets us prescribe all active and equality directional derivatives at once. -/
theorem LICQ.exists_direction (hq : LICQ g h x) (a : ι → ℝ) (b : κ → ℝ) :
    ∃ d : X, (∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ = a i) ∧
      ∀ j, ⟪gradient (h j) x, d⟫ = b j := by
  obtain ⟨d, hd⟩ := exists_inner_eq hq (Sum.elim (fun i : activeSet g x => a i) b)
  exact ⟨d, fun i hi => hd (.inl ⟨i, hi⟩), fun j => hd (.inr j)⟩

/-- Linear independence implies the Mangasarian–Fromovitz condition. -/
theorem LICQ.mfcq (hq : LICQ g h x) : MFCQ g h x := by
  constructor
  · intro b
    obtain ⟨d, _, hd⟩ := hq.exists_direction 0 b
    exact ⟨d, funext hd⟩
  · obtain ⟨d, hd, he⟩ := hq.exists_direction (fun _ => -1) 0
    exact ⟨d, fun i hi => (hd i hi).trans_lt neg_one_lt_zero, he⟩

/-- At a feasible point, linearization is an outer bound on the positive tangent cone. -/
theorem posTangentConeAt_subset_linearizedCone (hx : x ∈ feasibleSet g h)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x) :
    posTangentConeAt (feasibleSet g h) x ⊆ linearizedCone g h x := by
  intro d hd
  constructor
  · intro i hi
    have hm : IsMaxOn (g i) (feasibleSet g h) x := fun _ hy =>
      (hy.1 i).trans_eq (show g i x = 0 from hi).symm
    rw [inner_gradient_left]
    exact hm.isLocalMaxOn.hasFDerivWithinAt_nonpos (hg i).hasFDerivAt.hasFDerivWithinAt hd
  · intro j
    have hm : IsMaxOn (h j) (feasibleSet g h) x := fun _ hy =>
      ((hy.2 j).trans (hx.2 j).symm).le
    have hn : IsMinOn (h j) (feasibleSet g h) x := fun _ hy =>
      ((hx.2 j).trans (hy.2 j).symm).le
    have hj := (hh j).hasFDerivAt.hasFDerivWithinAt (s := feasibleSet g h)
    rw [inner_gradient_left]
    exact le_antisymm (hm.isLocalMaxOn.hasFDerivWithinAt_nonpos hj hd)
      (hn.isLocalMinOn.hasFDerivWithinAt_nonneg hj hd)

/-- Parameterize the level set by the kernel of the derivative and follow a line in it. -/
private theorem exists_level_curve {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {H : X → Y} {D : X →L[ℝ] Y} {d : X}
    (hD : HasStrictFDerivAt H D x) (hs : Function.Surjective D) (hd : D d = 0) :
    ∃ γ : ℝ → X, γ 0 = x ∧ HasDerivAt γ d 0 ∧ ∀ᶠ t in 𝓝 0, H (γ t) = H x := by
  have htop : D.range = ⊤ := LinearMap.range_eq_top.mpr hs
  let v : D.ker := ⟨d, hd⟩
  let l := fun t : ℝ => t • v
  have hl : HasDerivAt l v 0 := by simpa [l] using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have hl₀ : l 0 = 0 := zero_smul _ _
  refine ⟨hD.implicitFunction H D htop (H x) ∘ l, ?_,
    (hD.to_implicitFunction htop).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl hl₀.symm, ?_⟩
  · rw [Function.comp_apply, hl₀, hD.implicitFunction_apply_image]
  · have ht : Tendsto l (𝓝 0) (𝓝 0) := hl₀ ▸ hl.continuousAt.tendsto
    exact (tendsto_const_nhds.prodMk_nhds ht).eventually (hD.map_implicitFunction_eq htop)

private theorem eventually_nonpos_of_deriv_neg {φ : ℝ → ℝ} {r : ℝ}
    (hφ : HasDerivAt φ r 0) (h₀ : φ 0 = 0) (hr : r < 0) : ∀ᶠ t in 𝓝[>] 0, φ t ≤ 0 := by
  filter_upwards [hφ.tendsto_slope_zero_right.eventually (gt_mem_nhds hr),
    self_mem_nhdsWithin] with t ht ht₀
  have hn : t⁻¹ * φ t < 0 := by simpa [h₀] using ht
  exact le_of_not_gt fun hp => hn.not_ge (mul_nonneg (inv_pos.mpr ht₀).le hp.le)

variable [Fintype ι] [Fintype κ]

/-- A direction that strictly decreases all active inequalities can be realized on a
feasible curve when the equality derivative is onto. -/
private theorem mem_posTangentConeAt_of_strict (hx : x ∈ feasibleSet g h)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x)
    (hs : Function.Surjective (fun d : X => fun j => ⟪gradient (h j) x, d⟫))
    {d : X} (hd : ∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ < 0)
    (he : ∀ j, ⟪gradient (h j) x, d⟫ = 0) : d ∈ posTangentConeAt (feasibleSet g h) x := by
  let H := fun y j => h j y
  let D := ContinuousLinearMap.pi (fun j => fderiv ℝ (h j) x)
  have hD : HasStrictFDerivAt H D x := hasStrictFDerivAt_pi.mpr fun j =>
    (hh j).hasStrictFDerivAt ((hh j).differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  simp only [inner_gradient_left] at hs he
  obtain ⟨γ, hγ₀, hγ, hγH⟩ := exists_level_curve hD hs (funext he)
  have hγg : ∀ᶠ t in 𝓝[>] 0, ∀ i, g i (γ t) ≤ 0 := by
    apply eventually_all.mpr
    intro i
    have hi := (hg i).hasFDerivAt.comp_hasDerivAt_of_eq 0 hγ hγ₀.symm
    by_cases ha : i ∈ activeSet g x
    · apply eventually_nonpos_of_deriv_neg hi
      · rw [Function.comp_apply, hγ₀]
        exact ha
      · rw [← inner_gradient_left]
        exact hd i ha
    · have hlt : (g i ∘ γ) 0 < 0 := by
        rw [Function.comp_apply, hγ₀]
        exact lt_of_le_of_ne (hx.1 i) ha
      exact (hi.continuousAt.continuousWithinAt.tendsto.eventually (gt_mem_nhds hlt)).mono
        fun _ ht => le_of_lt ht
  apply hγ.mem_posTangentConeAt hγ₀
  filter_upwards [hγg, hγH.filter_mono nhdsWithin_le_nhds] with t ht heq
  exact ⟨ht, fun j => (congr_fun heq j).trans (hx.2 j)⟩

/-- Under MFCQ the linearized cone is exact. Perturb a linearized direction by
positive multiples of a strict direction, then use closedness of the tangent cone. -/
theorem MFCQ.posTangentConeAt_eq_linearizedCone (hq : MFCQ g h x) (hx : x ∈ feasibleSet g h)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    posTangentConeAt (feasibleSet g h) x = linearizedCone g h x := by
  refine Set.Subset.antisymm (posTangentConeAt_subset_linearizedCone hx hg
    (fun j => (hh j).differentiableAt one_ne_zero)) ?_
  intro d hd
  obtain ⟨hs, w, hw, he⟩ := hq
  have hc : IsClosed (posTangentConeAt (feasibleSet g h) x) := by
    rw [posTangentConeAt, tangentConeAt_eq_biInter_closure]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_closure
  have ht : Tendsto (fun t : ℝ => d + t • w) (𝓝[>] 0) (𝓝 d) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := d)).add (h₀.smul (tendsto_const_nhds (x := w)))
  apply hc.mem_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht
  apply mem_posTangentConeAt_of_strict hx hg hh hs
  · intro i hi
    rw [inner_add_right, real_inner_smul_right]
    exact add_neg_of_nonpos_of_neg (hd.1 i hi) (mul_neg_of_pos_of_neg ht (hw i hi))
  · intro j
    rw [inner_add_right, real_inner_smul_right, hd.2 j, he j, mul_zero, add_zero]

end Optimlib.NLP
