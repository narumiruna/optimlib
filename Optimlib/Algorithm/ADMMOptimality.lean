module

public import Optimlib.Algorithm.ADMMRate
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Optimlib.Convex.Epigraph

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.ADMMProblem

variable {X Z Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section Normed

variable [NormedSpace ℝ X] [NormedSpace ℝ Z]

private theorem block_min_of_support {f : X → EReal} {A : X →ₗ[ℝ] Y} {c y : Y} {ρ : ℝ} {p : X}
    (hf : IsProperFunction f) (hρ : 0 < ρ) (hc : A p + c = 0)
    (hp : p ∈ effectiveDomain f ∧ ∀ x ∈ effectiveDomain f,
      (f p).toReal - (f x).toReal ≤ ⟪y, A x - A p⟫) :
    IsMinOn (admmBlockObjective f A c y ρ) Set.univ p := by
  refine isMinOn_univ_iff.mpr fun x => ?_
  by_cases hx : f x = ⊤
  · unfold admmBlockObjective
    rw [hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top
  rw [admmBlockObjective, admmBlockObjective, hc, inner_zero_right, norm_zero,
    show c = -A p from eq_neg_of_add_eq_zero_right hc, ← sub_eq_add_neg,
    ← hf.coe_toReal hp.1, ← hf.coe_toReal hx, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith only [hp.2 x hx, mul_nonneg (half_pos hρ).le (sq_nonneg ‖A x - A p‖)]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  {P : ADMMProblem X Z Y} {p : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

private theorem isSaddle_iff_optimality :
    P.IsSaddle p ↔ P.residual p = 0 ∧
      (p.x ∈ effectiveDomain P.f ∧ ∀ x ∈ effectiveDomain P.f,
        (P.f p.x).toReal - (P.f x).toReal ≤ ⟪p.y, P.A x - P.A p.x⟫) ∧
      (p.z ∈ effectiveDomain P.g ∧ ∀ z ∈ effectiveDomain P.g,
        (P.g p.z).toReal - (P.g z).toReal ≤ ⟪p.y, P.B z - P.B p.z⟫) := by
  constructor
  · intro hp
    refine ⟨hp.feasible, ⟨hp.x_mem, fun x hx => ?_⟩, hp.z_mem, fun z hz => ?_⟩
    · have h := hp.lower ⟨x, p.z, p.y⟩ hx hp.z_mem
      simp only [value, residual, ← sub_eq_zero.mp hp.feasible, add_sub_add_right_eq_sub] at h
      linarith only [h]
    · have h := hp.lower ⟨p.x, z, p.y⟩ hp.x_mem hz
      simp only [value, residual, ← sub_eq_zero.mp hp.feasible, add_sub_add_left_eq_sub] at h
      linarith only [h]
  · rintro ⟨hr, ⟨hx, hf⟩, hz, hg⟩
    refine ⟨hx, hz, hr, fun s hs ht => ?_⟩
    rw [value, value, residual, ← sub_eq_zero.mp hr, add_sub_add_comm, inner_add_right]
    linarith only [hf s.x hs, hg s.z ht]

theorem step_self_iff : P.Step p p ↔ P.IsSaddle p := by
  rw [isSaddle_iff_optimality]
  constructor
  · intro h
    have he : P.ρ • P.residual p = 0 := add_eq_left.mp h.update.symm
    refine ⟨(smul_eq_zero.mp he).resolve_left P.ρ_pos.ne', ?_, h.z_optimality⟩
    simpa only [sub_self, smul_zero, sub_zero] using h.x_optimality
  · rintro ⟨hr, hx, hz⟩
    refine ⟨block_min_of_support P.proper_f P.ρ_pos ?_ hx,
      block_min_of_support P.proper_g P.ρ_pos ?_ hz, by rw [hr, smul_zero, add_zero]⟩
    · rwa [← add_sub_assoc]
    · rwa [← add_sub_assoc, add_comm]

theorem IsOrbit.residual_sq_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) {k : ℕ} (hk : 0 < k) :
    ‖P.residual (u (k + 1))‖ ^ 2 ≤ P.potential p (u 0) / k := by
  obtain ⟨h, h'⟩ := hu.jointResidualSq_le hp hk
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans (h.trans h')

end Normed

variable [FiniteDimensional ℝ Y]

section FirstBlock

variable [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

private theorem adjoint_subgradient_iff {f : X → EReal} (hf : IsProperFunction f)
    (A : X →ₗ[ℝ] Y) (p : X) (y : Y) :
    -A.toContinuousLinearMap.adjoint y ∈ convexSubdiff f p ↔ p ∈ effectiveDomain f ∧
      ∀ x ∈ effectiveDomain f, (f p).toReal - (f x).toReal ≤ ⟪y, A x - A p⟫ := by
  by_cases hp : p ∈ effectiveDomain f
  · rw [mem_convexSubdiff_iff_on_domain hf hp, and_iff_right hp]
    simp only [inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      LinearMap.coe_toContinuousLinearMap', ← sub_eq_add_neg, sub_le_comm]
  · exact iff_of_false (fun h => hp h.1) (fun h => hp h.1)

variable [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {P : ADMMProblem X Z Y}
  {s t p : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

noncomputable def dualResidual (P : ADMMProblem X Z Y) (s t : ADMMState X Z Y) : X :=
  P.ρ • P.A.toContinuousLinearMap.adjoint (P.B t.z - P.B s.z)

theorem Step.x_subgradient (h : P.Step s t) :
    -P.A.toContinuousLinearMap.adjoint t.y + P.dualResidual s t ∈ convexSubdiff P.f t.x := by
  have hx := (adjoint_subgradient_iff P.proper_f P.A t.x _).mpr h.x_optimality
  rwa [map_sub, map_smul, neg_sub, sub_eq_neg_add] at hx

theorem IsOrbit.dualResidual_sq_le (hu : P.IsOrbit u) (hp : P.IsSaddle p) {k : ℕ} (hk : 0 < k) :
    ‖P.dualResidual (u k) (u (k + 1))‖ ^ 2 ≤
      P.ρ ^ 2 * ‖P.A.toContinuousLinearMap.adjoint‖ ^ 2 * P.potential p (u 0) / k := by
  obtain ⟨h, h'⟩ := hu.jointResidualSq_le hp hk
  have hd : ‖P.B (u (k + 1)).z - P.B (u k).z‖ ^ 2 ≤ P.potential p (u 0) / k :=
    (le_add_of_nonneg_left (sq_nonneg _)).trans (h.trans h')
  rw [dualResidual, norm_smul, Real.norm_of_nonneg P.ρ_pos.le, mul_pow, mul_div_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have ha := pow_le_pow_left₀ (norm_nonneg _) (P.A.toContinuousLinearMap.adjoint.le_opNorm
    (P.B (u (k + 1)).z - P.B (u k).z)) 2
  rw [mul_pow] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left hd (sq_nonneg _))

theorem IsOrbit.tendsto_dualResidual (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    Tendsto (fun k => P.dualResidual (u k) (u (k + 1))) atTop (𝓝 0) := by
  have ht := tendsto_zero_of_le_div (e := fun k => ‖P.dualResidual (u k) (u (k + 1))‖ ^ 2)
    (fun _ => sq_nonneg _) (fun _ hk => hu.dualResidual_sq_le hp hk)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using ht.sqrt

end FirstBlock

variable [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem Step.z_subgradient [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : ADMMProblem X Z Y} {s t : ADMMState X Z Y} (h : P.Step s t) :
    -P.B.toContinuousLinearMap.adjoint t.y ∈ convexSubdiff P.g t.z :=
  (adjoint_subgradient_iff P.proper_g P.B t.z t.y).mpr h.z_optimality

variable [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] {P : ADMMProblem X Z Y}
  {s t p : ADMMState X Z Y}

theorem isSaddle_iff_kkt : P.IsSaddle p ↔ P.residual p = 0 ∧
    -P.A.toContinuousLinearMap.adjoint p.y ∈ convexSubdiff P.f p.x ∧
    -P.B.toContinuousLinearMap.adjoint p.y ∈ convexSubdiff P.g p.z := by
  rw [isSaddle_iff_optimality, adjoint_subgradient_iff P.proper_f,
    adjoint_subgradient_iff P.proper_g]

theorem Step.isSaddle_of_residuals_eq_zero (h : P.Step s t) (hr : P.residual t = 0)
    (hd : P.dualResidual s t = 0) : P.IsSaddle t := by
  refine isSaddle_iff_kkt.mpr ⟨hr, ?_, h.z_subgradient⟩
  simpa only [hd, add_zero] using h.x_subgradient

end Optimlib.ADMMProblem
