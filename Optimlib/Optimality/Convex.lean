/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Descent
public import Optimlib.Optimality.FirstOrder
public import Optimlib.Problem.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Affine

/-!
# Convex nonlinear programs

An affine equality is expressed by its exact first-order expansion at the candidate.
KKT suffices for global optimality without a constraint qualification. Under Slater's
condition the converse holds even for dependent equalities: perturb each linearized
direction towards a strictly feasible point, staying in the equality space.
-/

public section

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.NLP

variable {X ι κ : Type*} {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

/-- A solution satisfies every constraint and minimizes the objective among such points. -/
theorem mem_minimizers_feasibleSet_iff :
    x ∈ minimizers f (feasibleSet g h) ↔
      (∀ i, g i x ≤ 0) ∧ (∀ j, h j x = 0) ∧
        ∀ y, (∀ i, g i y ≤ 0) → (∀ j, h j y = 0) → f x ≤ f y := by
  rw [mem_minimizers_iff, isMinOn_iff]
  simp only [feasibleSet, mem_ofPred_eq, and_assoc, and_imp]

/-- Replacing functional constraints by an equivalent set preserves all minimizers. -/
theorem minimizers_feasibleSet_eq {S : Set X}
    (hS : ∀ y, ((∀ i, g i y ≤ 0) ∧ ∀ j, h j y = 0) ↔ y ∈ S) :
    minimizers f (feasibleSet g h) = minimizers f S :=
  congrArg (minimizers f) (Set.ext hS)

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- Continuous affine maps satisfy the exact expansion used for equality constraints. -/
theorem affine_eq_add_inner_gradient (a : X →ᴬ[ℝ] ℝ) (x y : X) :
    a y = a x + ⟪gradient a x, y - x⟫ := by
  rw [inner_gradient_left, a.hasFDerivAt.fderiv, ← sub_eq_iff_eq_add']
  exact (a.contLinear_apply_vsub y x).symm

variable [Fintype ι] [Fintype κ]

/-- A KKT certificate for a convex objective, convex inequalities and affine equalities
proves global optimality. Only differentiability at the candidate is required. -/
theorem KKT.mem_minimizers {μ : ι → ℝ} {ν : κ → ℝ} (hk : KKT f g h x μ ν)
    (hf : ConvexOn ℝ univ f) (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j y, h j y = h j x + ⟪gradient (h j) x, y - x⟫)
    (df : DifferentiableAt ℝ f x) (dg : ∀ i, DifferentiableAt ℝ (g i) x) :
    x ∈ minimizers f (feasibleSet g h) := by
  refine ⟨hk.feasible, isMinOn_iff.mpr fun y hy => ?_⟩
  have hi : ∑ i, μ i * ⟪gradient (g i) x, y - x⟫ ≤ 0 := by
    refine Finset.sum_nonpos fun i _ => ?_
    have hb := (add_inner_gradient_le_of_convexOn (hg i) (mem_univ x) (mem_univ y)
      (dg i)).trans (hy.1 i)
    simpa only [mul_add, hk.complementary, zero_add, mul_zero] using
      mul_le_mul_of_nonneg_left hb (hk.nonneg i)
  have he (j : κ) : ⟪gradient (h j) x, y - x⟫ = 0 := by
    simpa only [hy.2, hk.feasible.2, zero_add] using (hh j y).symm
  have hs := congrArg (fun v => ⟪v, y - x⟫) hk.stationarity
  simp only [inner_add_left, sum_inner, real_inner_smul_left, he, mul_zero, Finset.sum_const_zero,
    add_zero, inner_zero_left] at hs
  have hb := add_inner_gradient_le_of_convexOn hf (mem_univ x) (mem_univ y) df
  linarith only [hb, hi, hs]

omit [FiniteDimensional ℝ X] in
private theorem tendsto_ray (x d : X) :
    Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  simpa using (tendsto_const_nhds (x := x)).add (ht.smul (tendsto_const_nhds (x := d)))

private theorem tendsto_directional_quotient (df : DifferentiableAt ℝ f x) (d : X) :
    Tendsto (fun t : ℝ => t⁻¹ * (f (x + t • d) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, d⟫) := by
  have h := df.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x) (by simp)
  rw [inner_gradient_left]
  simpa using h.tendsto_slope_zero_right

omit [Fintype κ] in
/-- A direction strictly decreasing the active inequalities is feasible for small positive
steps if it preserves the affine equalities. -/
private theorem nonneg_of_strict_direction (hx : x ∈ localMinimizers f (feasibleSet g h))
    (hh : ∀ j y, h j y = h j x + ⟪gradient (h j) x, y - x⟫)
    (df : DifferentiableAt ℝ f x) (dg : ∀ i, DifferentiableAt ℝ (g i) x) {d : X}
    (hi : ∀ i ∈ activeSet g x, ⟪gradient (g i) x, d⟫ < 0)
    (he : ∀ j, ⟪gradient (h j) x, d⟫ = 0) :
    0 ≤ ⟪gradient f x, d⟫ := by
  have ht := tendsto_ray x d
  have hgi : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, g i (x + t • d) ≤ 0 := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx.1.1 i).eq_or_lt with ha | ha
    · have hq := (tendsto_directional_quotient (dg i) d).eventually_lt_const (hi i ha)
      filter_upwards [self_mem_nhdsWithin, hq] with t (ht' : 0 < t) hq'
      simpa [ha] using ((inv_mul_lt_iff₀ ht').mp hq').le
    · exact ((dg i).continuousAt.tendsto.comp ht).eventually_le_const ha
  have hfeas : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝[feasibleSet g h] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ht, hgi.mono fun t hg => ⟨hg, fun j => ?_⟩⟩
    rw [hh, hx.1.2, add_sub_cancel_left, real_inner_smul_right, he, mul_zero, add_zero]
  apply ge_of_tendsto (tendsto_directional_quotient df d)
  filter_upwards [self_mem_nhdsWithin, hfeas.eventually hx.2] with t (ht' : 0 < t) hf
  exact mul_nonneg (inv_nonneg.mpr ht'.le) (sub_nonneg.mpr hf)

/-- Slater's condition yields KKT multipliers at a local minimizer. Neither independence
of the affine equalities nor convexity of the objective is needed for necessity. -/
theorem exists_kkt_of_slater (hx : x ∈ localMinimizers f (feasibleSet g h))
    (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j y, h j y = h j x + ⟪gradient (h j) x, y - x⟫)
    (df : DifferentiableAt ℝ f x) (dg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hs : ∃ z, (∀ i, g i z < 0) ∧ ∀ j, h j z = 0) :
    ∃ μ ν, KKT f g h x μ ν := by
  obtain ⟨z, hz, he⟩ := hs
  refine exists_kkt_of_linearizedCone hx.1 fun d hd => ?_
  -- Perturb towards the Slater point, then let the perturbation tend to zero.
  apply ge_of_tendsto (tendsto_const_nhds.inner (tendsto_ray d (z - x)))
  filter_upwards [self_mem_nhdsWithin] with t (ht' : 0 < t)
  refine nonneg_of_strict_direction hx hh df dg ?_ ?_
  · intro i hi
    have hb := (add_inner_gradient_le_of_convexOn (hg i) (mem_univ x) (mem_univ z)
      (dg i)).trans_lt (hz i)
    rw [show g i x = 0 from hi, zero_add] at hb
    rw [inner_add_right, real_inner_smul_right]
    exact add_neg_of_nonpos_of_neg (hd.1 i hi) (mul_neg_of_pos_of_neg ht' hb)
  · intro j
    have hj : ⟪gradient (h j) x, z - x⟫ = 0 := by
      simpa only [he, hx.1.2, zero_add] using (hh j z).symm
    rw [inner_add_right, real_inner_smul_right, hd.2, hj, mul_zero, add_zero]

/-- Under Slater's condition, the global solutions are precisely the KKT points. -/
theorem mem_minimizers_iff_exists_kkt_of_slater (hf : ConvexOn ℝ univ f)
    (hg : ∀ i, ConvexOn ℝ univ (g i))
    (hh : ∀ j y, h j y = h j x + ⟪gradient (h j) x, y - x⟫)
    (df : DifferentiableAt ℝ f x) (dg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hs : ∃ z, (∀ i, g i z < 0) ∧ ∀ j, h j z = 0) :
    x ∈ minimizers f (feasibleSet g h) ↔ ∃ μ ν, KKT f g h x μ ν :=
  ⟨fun hx => exists_kkt_of_slater (minimizers_subset_localMinimizers _ _ hx) hg hh df dg hs,
    fun ⟨_, _, hk⟩ => hk.mem_minimizers hf hg hh df dg⟩

end Optimlib.NLP
