/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticObjective
public import Optimlib.Optimality.Convex
public import Optimlib.Optimality.Guignard
public import Optimlib.Problem.NearestPoint
import Mathlib.Analysis.Calculus.TangentCone.Deriv

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology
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

omit [Fintype κ] in
theorem acq_qpFeasible (hx : x ∈ qpFeasible a b d e) :
    NLP.ACQ (fun i y => ⟪a i, y⟫ - b i) (fun j y => ⟪d j, y⟫ - e j) x := by
  refine Subset.antisymm (NLP.posTangentConeAt_subset_linearizedCone hx
    (fun i => (hasGradientAt_inner_sub_const (a i) (b i) x).differentiableAt)
    (fun j => (hasGradientAt_inner_sub_const (d j) (e j) x).differentiableAt)) ?_
  intro v hv
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  apply hd.mem_posTangentConeAt (by simp)
  have hi : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, ⟪a i, x + t • v⟫ - b i ≤ 0 := by
    refine eventually_all.mpr fun i => ?_
    rcases (hx.1 i).eq_or_lt with he | he
    · have hvi := hv.1 i he
      rw [(hasGradientAt_inner_sub_const _ _ _).gradient] at hvi
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      dsimp only at he
      rw [inner_add_right, real_inner_smul_right, add_sub_right_comm, he, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos ht.le hvi
    · have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
        simpa using hd.continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
      exact ((hasGradientAt_inner_sub_const (a i) (b i) x).continuousAt.tendsto.comp ht).eventually_le_const he
  filter_upwards [hi] with t ht
  refine ⟨ht, fun j => ?_⟩
  have hvj := hv.2 j
  rw [(hasGradientAt_inner_sub_const _ _ _).gradient] at hvj
  dsimp only
  rw [inner_add_right, real_inner_smul_right, hvj, mul_zero, add_zero]
  exact hx.2 j

theorem exists_qpCertificate_of_localMin (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hx : x ∈ qpFeasible a b d e) (hm : IsLocalMinOn (quadraticObjective Q c) (qpFeasible a b d e) x) :
    ∃ μ ν, QPCertificate Q c a b d e x μ ν := by
  have hf := hasGradientAt_quadraticObjective hs c x
  obtain ⟨μ, ν, hk⟩ := (acq_qpFeasible hx).gcq.exists_kkt hx hm hf.differentiableAt
  refine ⟨μ, ν, hx, hk.nonneg, hk.complementary, ?_⟩
  simpa only [hf.gradient, (hasGradientAt_inner_sub_const _ _ _).gradient] using hk.stationarity

theorem mem_minimizers_iff_exists_qpCertificate (hs : ∀ u v, ⟪Q u, v⟫ = ⟪u, Q v⟫)
    (hpos : ∀ u, 0 ≤ ⟪Q u, u⟫) :
    x ∈ minimizers (quadraticObjective Q c) (qpFeasible a b d e) ↔
      ∃ μ ν, QPCertificate Q c a b d e x μ ν :=
  ⟨fun hm => exists_qpCertificate_of_localMin hs hm.1 hm.2.isLocalMinOn,
    fun ⟨_, _, hk⟩ => hk.mem_minimizers hs hpos⟩

end Optimlib
