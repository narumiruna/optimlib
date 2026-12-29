/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticObjective
public import Optimlib.Optimality.Convex
public import Optimlib.Problem.NearestPoint

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Q : H →L[ℝ] H}

theorem convexOn_quadraticObjective (hpos : ∀ u, 0 ≤ ⟪Q u, u⟫) (c : H) :
    ConvexOn ℝ univ (quadraticObjective Q c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h := mul_nonneg (mul_nonneg ha hb) (hpos (x - y))
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at h
  rw [eq_sub_of_add_eq' hab] at h ⊢
  simp only [quadraticObjective, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
  linarith only [h]

theorem minimizers_quadraticObjective_id (z : H) (S : Set H) :
    minimizers (quadraticObjective (.id ℝ H) z) S = minimizers (halfSquaredDist z) S := by
  have heq (x : H) : halfSquaredDist z x = quadraticObjective (.id ℝ H) z x + ‖z‖ ^ 2 / 2 := by
    rw [halfSquaredDist, norm_sub_sq_real, quadraticObjective, ContinuousLinearMap.id_apply,
      real_inner_self_eq_norm_sq, real_inner_comm z x]
    ring
  ext x
  simp only [mem_minimizers_iff, isMinOn_iff, heq, add_le_add_iff_right]

def qpFeasible (a : ι → H) (b : ι → ℝ) (d : κ → H) (e : κ → ℝ) : Set H :=
  NLP.feasibleSet (fun i y => ⟪a i, y⟫ - b i) (fun j y => ⟪d j, y⟫ - e j)

variable {a : ι → H} {b : ι → ℝ} {d : κ → H} {e : κ → ℝ} {c x : H}

theorem mem_qpFeasible_iff :
    x ∈ qpFeasible a b d e ↔ (∀ i, ⟪a i, x⟫ ≤ b i) ∧ ∀ j, ⟪d j, x⟫ = e j := by
  simp only [qpFeasible, NLP.feasibleSet, mem_ofPred_eq, sub_nonpos, sub_eq_zero]

variable [Fintype ι] [Fintype κ]

structure QPCertificate (Q : H →L[ℝ] H) (c : H) (a : ι → H) (b : ι → ℝ)
    (d : κ → H) (e : κ → ℝ) (x : H) (μ : ι → ℝ) (ν : κ → ℝ) : Prop where
  feasible : x ∈ qpFeasible a b d e
  nonneg : ∀ i, 0 ≤ μ i
  complementary : ∀ i, μ i * (⟪a i, x⟫ - b i) = 0
  stationarity : Q x - c + ∑ i, μ i • a i + ∑ j, ν j • d j = 0

variable [FiniteDimensional ℝ H] {μ : ι → ℝ} {ν : κ → ℝ}

private theorem hasGradientAt_inner_sub_const (a : H) (b : ℝ) (x : H) :
    HasGradientAt (fun y => ⟪a, y⟫ - b) a x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact (innerSL ℝ a).hasFDerivAt.sub_const b

theorem QPCertificate.kkt (hc : QPCertificate Q c a b d e x μ ν)
    (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) :
    NLP.KKT (quadraticObjective Q c) (fun i y => ⟪a i, y⟫ - b i)
      (fun j y => ⟪d j, y⟫ - e j) x μ ν := by
  refine ⟨hc.feasible, hc.nonneg, hc.complementary, ?_⟩
  simp only [(hasGradientAt_quadraticObjective hs c x).gradient,
    (hasGradientAt_inner_sub_const _ _ x).gradient]
  exact hc.stationarity

theorem QPCertificate.mem_minimizers (hc : QPCertificate Q c a b d e x μ ν)
    (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫) (hpos : ∀ u, 0 ≤ ⟪Q u, u⟫) :
    x ∈ minimizers (quadraticObjective Q c) (qpFeasible a b d e) := by
  refine (hc.kkt hs).mem_minimizers (convexOn_quadraticObjective hpos c) ?_ ?_
    (hasGradientAt_quadraticObjective hs c x).differentiableAt
    (fun i => (hasGradientAt_inner_sub_const (a i) (b i) x).differentiableAt)
  · intro i
    exact ((innerSL ℝ (a i)).toLinearMap.convexOn convex_univ).sub (concaveOn_const _ convex_univ)
  · intro j y
    rw [(hasGradientAt_inner_sub_const (d j) (e j) x).gradient, inner_sub_right]
    ring

end Optimlib
