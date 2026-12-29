/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Duality.AffineBound
public import Optimlib.Duality.Slater

/-!
# Refined Slater condition

The common domain stays in the dual infimum. Only the nonlinear rows require
strict feasibility. The affine rows have separate multipliers, even when some
inequalities are equalities on the entire feasible set.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Mixed

variable {X ι κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fintype ι] [Fintype κ] [Fintype τ]

section Definitions

variable (D : Set X) (f : X → ℝ) (g : ι → X → ℝ)
  (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
  (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ)

/-- Domain, affine constraints and nonlinear inequalities. -/
def feasibleSet : Set X := {x | x ∈ D ∧ x ∈ polyhedron B d A b ∧ ∀ i, g i x ≤ 0}

/-- The equality multiplier has no sign restriction. -/
noncomputable def lagrangian (l : EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ κ)
    (ν : EuclideanSpace ℝ τ) (x : X) : ℝ :=
  f x + ∑ i, l i * g i x + ⟪μ, B x - d⟫ + ⟪ν, A x - b⟫

/-- Relax every row, but not the domain. -/
noncomputable def dualFunction (l : EuclideanSpace ℝ ι) (μ : EuclideanSpace ℝ κ)
    (ν : EuclideanSpace ℝ τ) : EReal :=
  optimalValue (lagrangian f g B d A b l μ ν) D

/-- Supremum over the three multiplier blocks. -/
noncomputable def dualValue : EReal :=
  ⨆ l ≥ 0, ⨆ μ ≥ 0, ⨆ ν, dualFunction D f g B d A b l μ ν

end Definitions

variable {D : Set X} {f : X → ℝ} {g : ι → X → ℝ}
  {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}
  {l : EuclideanSpace ℝ ι} {μ : EuclideanSpace ℝ κ} {ν : EuclideanSpace ℝ τ} {p : ℝ}

private theorem lagrangian_le_perturbed {x : X} {u : EuclideanSpace ℝ ι}
    {w : EuclideanSpace ℝ κ} {v : EuclideanSpace ℝ τ} (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (hx : x ∈ polyhedron B (d + w) A (b + v)) (hg : ∀ i, g i x ≤ u i) :
    lagrangian f g B d A b l μ ν x ≤ f x + ⟪l, u⟫ + ⟪μ, w⟫ + ⟪ν, v⟫ := by
  have he : A x - b = v := by rw [hx.2, add_sub_cancel_left]
  have hi : B x - d ≤ w := sub_le_iff_le_add'.mpr hx.1
  rw [lagrangian, he, PiLp.inner_apply l, PiLp.inner_apply μ, PiLp.inner_apply μ]
  simp only [Real.inner_apply]
  exact add_le_add_left (add_le_add
    (add_le_add_right (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i) (hl i)) _)
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j) (hμ j))) _

/-- Weak duality for each feasible multiplier triple. -/
theorem dualFunction_le_optimalValue (hl : 0 ≤ l) (hμ : 0 ≤ μ) :
    dualFunction D f g B d A b l μ ν ≤ optimalValue f (feasibleSet D g B d A b) := by
  refine le_optimalValue_iff.mpr fun x hx =>
    (optimalValue_le _ hx.1).trans (EReal.coe_le_coe ?_)
  simpa using lagrangian_le_perturbed (f := f) (ν := ν) (u := 0) (d := d) (w := 0)
    (b := b) (v := 0) (B := B) (A := A) (x := x) (g := g) hl hμ (by simpa using hx.2.1) hx.2.2

/-- Weak duality also covers an empty feasible set and a value of `⊥`. -/
theorem weak_duality : dualValue D f g B d A b ≤ optimalValue f (feasibleSet D g B d A b) :=
  iSup₂_le fun _ hl => iSup₂_le fun _ hμ => iSup_le fun _ => dualFunction_le_optimalValue hl hμ

/-- Support the perturbed optimal value with the negatives of all three
multipliers. An infeasible perturbation has value `⊤`. -/
theorem rhs_support (hl : 0 ≤ l) (hμ : 0 ≤ μ)
    (hp : dualFunction D f g B d A b l μ ν = (p : EReal))
    (u : EuclideanSpace ℝ ι) (w : EuclideanSpace ℝ κ) (v : EuclideanSpace ℝ τ) :
    ((p - ⟪l, u⟫ - ⟪μ, w⟫ - ⟪ν, v⟫ : ℝ) : EReal) ≤
      optimalValue f {x | x ∈ D ∧ x ∈ polyhedron B (d + w) A (b + v) ∧ ∀ i, g i x ≤ u i} := by
  apply le_optimalValue_iff.mpr
  rintro x ⟨hx, hi, hg⟩
  have h₁ := EReal.coe_le_coe_iff.mp (hp.ge.trans (optimalValue_le _ hx))
  have h₂ := lagrangian_le_perturbed (f := f) (ν := ν) (g := g) hl hμ hi hg
  exact EReal.coe_le_coe (by linarith)

private theorem mem_interior_orthant {z : EuclideanSpace ℝ ι} (hz : ∀ i, 0 < z i) :
    z ∈ interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
  let U := ⋂ i, {y : EuclideanSpace ℝ ι | 0 < y i}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
  exact interior_maximal (fun y hy => (mem_nonnegOrthant y).mpr fun i =>
    (show 0 < y i from Set.mem_iInter.mp hy i).le) ho (Set.mem_iInter.mpr hz)

variable [FiniteDimensional ℝ X]

/-- Slater on `D ∩ P` first produces the nonlinear multipliers. The affine
bound then removes `P` without changing the domain or the lower bound. -/
theorem exists_multipliers (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hs : ∃ x ∈ intrinsicInterior ℝ D, x ∈ polyhedron B d A b ∧ ∀ i, g i x < 0)
    (hp : ∀ x ∈ feasibleSet D g B d A b, p ≤ f x) :
    ∃ l μ ν, 0 ≤ l ∧ 0 ≤ μ ∧ ∀ x ∈ D, p ≤ lagrangian f g B d A b l μ ν x := by
  obtain ⟨z, hz, hzP, hgz⟩ := hs
  let G : X → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 fun i => g i x
  let S := D ∩ polyhedron B d A b
  have hc : Convex ℝ S := hf.1.inter convex_polyhedron
  have hg' : ConeConvexOn (nonnegOrthant ι) D G := by
    refine ⟨hf.1, fun x hx y hy r s hr hs hrs => (mem_nonnegOrthant _).mpr fun i => ?_⟩
    exact sub_nonneg.mpr ((hg i).2 hx hy hr hs hrs)
  have hS : ConeConvexOn (nonnegOrthant ι) S G :=
    ⟨hc, fun x hx y hy => hg'.2 x hx.1 y hy.1⟩
  have hs : ∃ x ∈ S, -G x ∈ interior (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) :=
    ⟨z, ⟨intrinsicInterior_subset hz, hzP⟩, mem_interior_orthant fun i => neg_pos.mpr (hgz i)⟩
  obtain ⟨l, hl, hlb⟩ := exists_lagrangeMultiplier_of_slater
    (hf.subset Set.inter_subset_left hc) hS hs (v := p) fun x hx hxg =>
      hp x ⟨hx.1, hx.2, fun i => neg_nonneg.mp ((mem_nonnegOrthant _).mp hxg i)⟩
  have hu : ConvexOn ℝ D (fun x => Optimlib.lagrangian f G x l) := by
    apply hf.add (g := fun x => ⟪G x, l⟫)
    refine ⟨hf.1, fun x hx y hy r s hr hs hrs => ?_⟩
    have h := ProperCone.mem_innerDual.mp hl (hg'.2 x hx y hy r s hr hs hrs)
    rwa [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      sub_nonneg] at h
  obtain ⟨μ, ν, hμ, hb⟩ := exists_affine_multipliers hu ⟨z, hz, hzP⟩ hlb
  rw [innerDual_nonnegOrthant] at hl
  refine ⟨l, μ, ν, (mem_nonnegOrthant _).mp hl, hμ, fun x hx => ?_⟩
  simpa [lagrangian, Optimlib.lagrangian, G, PiLp.inner_apply] using hb x hx

/-- Finite primal value implies equality of values and dual attainment, with
no assumption that any primal point attains the infimum. -/
theorem strong_duality (hf : ConvexOn ℝ D f) (hg : ∀ i, ConvexOn ℝ D (g i))
    (hs : ∃ x ∈ intrinsicInterior ℝ D, x ∈ polyhedron B d A b ∧ ∀ i, g i x < 0)
    (hp : optimalValue f (feasibleSet D g B d A b) = (p : EReal)) :
    dualValue D f g B d A b = (p : EReal) ∧
      ∃ l μ ν, 0 ≤ l ∧ 0 ≤ μ ∧ dualFunction D f g B d A b l μ ν = (p : EReal) := by
  obtain ⟨l, μ, ν, hl, hμ, h⟩ := exists_multipliers hf hg hs (p := p) fun x hx =>
    EReal.coe_le_coe_iff.mp (hp.ge.trans (optimalValue_le f hx))
  have he : dualFunction D f g B d A b l μ ν = (p : EReal) :=
    le_antisymm ((dualFunction_le_optimalValue hl hμ).trans hp.le)
      (le_optimalValue_iff.mpr fun x hx => EReal.coe_le_coe (h x hx))
  refine ⟨le_antisymm (weak_duality.trans hp.le) (he.ge.trans ?_), l, μ, ν, hl, hμ, he⟩
  unfold dualValue
  exact le_iSup₂_of_le l hl (le_iSup₂_of_le μ hμ (le_iSup _ ν))

end Optimlib.Mixed
