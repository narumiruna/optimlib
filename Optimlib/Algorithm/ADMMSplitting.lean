/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.ADMM
public import Optimlib.Algorithm.DouglasRachford
public import Optimlib.Convex.ConjugateClosed
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# ADMM as dual Douglas–Rachford splitting

With unscaled multipliers the splitting variable is `w = y - ρ • B z`. Its
first shadow equals `y` after the first complete ADMM step, not necessarily at
initialization. In finite dimensions, a saddle point gives convergence of the
multiplier and both linear images along any exact orbit. Injectivity recovers
the corresponding primal variable, one block at a time.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- A conjugate evaluated at the negative adjoint, with a linear term for the right hand side. -/
noncomputable def admmDualBlock (f : X → EReal) (A : X →ₗ[ℝ] Y) (b y : Y) : EReal :=
  fenchelConjugate f (-A.toContinuousLinearMap.adjoint y) + ↑⟪b, y⟫

private theorem realEpigraph_admmDualBlock (f : X → EReal) (A : X →ₗ[ℝ] Y) (b : Y) :
    realEpigraph (admmDualBlock f A b) =
      (fun p : Y × ℝ => (-A.toContinuousLinearMap.adjoint p.1, p.2 - ⟪b, p.1⟫)) ⁻¹'
        realEpigraph (fenchelConjugate f) := by
  ext p
  simp only [mem_realEpigraph, Set.mem_preimage, admmDualBlock, EReal.coe_sub,
    EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]

private theorem convex_admmDualBlock (f : X → EReal) (A : X →ₗ[ℝ] Y) (b : Y) :
    Convex ℝ (realEpigraph (admmDualBlock f A b)) := by
  rw [realEpigraph_admmDualBlock]
  apply (convex_realEpigraph_fenchelConjugate f).is_linear_preimage
  constructor
  · intro p q
    simp only [Prod.fst_add, Prod.snd_add, map_add, neg_add, inner_add_right,
      add_sub_add_comm, Prod.mk_add_mk]
  · intro c p
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_neg, real_inner_smul_right,
      Prod.smul_mk, smul_eq_mul, mul_sub]

private theorem closed_admmDualBlock (f : X → EReal) (A : X →ₗ[ℝ] Y) (b : Y) :
    LowerSemicontinuous (admmDualBlock f A b) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_admmDualBlock]
  exact (lowerSemicontinuous_iff_isClosed_realEpigraph.mp
    (lowerSemicontinuous_fenchelConjugate f)).preimage (by fun_prop)

/-- A block comparison gives a subgradient of the dual composite. Only the inclusion
from a subgradient of the conjugate to one of the composite is needed. -/
theorem admmDualBlock_subgradient {f : X → EReal} {A : X →ₗ[ℝ] Y} {x : X} {y : Y} (b : Y)
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hx : x ∈ effectiveDomain f) (h : ∀ z ∈ effectiveDomain f,
      (f x).toReal - (f z).toReal ≤ ⟪y, A z - A x⟫) :
    b - A x ∈ convexSubdiff (admmDualBlock f A b) y := by
  have ha : -A.toContinuousLinearMap.adjoint y ∈ convexSubdiff f x := by
    refine ⟨hx, hf.ne_bot x, fun z => ?_⟩
    by_cases hz : f z = ⊤
    · rw [hz]; exact le_top
    rw [← hf.coe_toReal hx, ← hf.coe_toReal hz, ← EReal.coe_add, EReal.coe_le_coe_iff,
      inner_neg_left, ContinuousLinearMap.adjoint_inner_left, map_sub,
      LinearMap.coe_toContinuousLinearMap']
    linarith only [h z hz]
  have hs := (mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl _ _).mp ha
  refine ⟨EReal.add_ne_top hs.1 (EReal.coe_ne_top _),
    EReal.add_ne_bot_iff.mpr ⟨hs.2.1, EReal.coe_ne_bot _⟩, fun v => ?_⟩
  have he : ⟪b, y⟫ + ⟪b - A x, v - y⟫ =
      ⟪x, -A.toContinuousLinearMap.adjoint v - -A.toContinuousLinearMap.adjoint y⟫ + ⟪b, v⟫ := by
    rw [inner_sub_right x, inner_neg_right, inner_neg_right,
      ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right,
      LinearMap.coe_toContinuousLinearMap', inner_sub_left, inner_sub_right, inner_sub_right]
    ring
  rw [admmDualBlock, admmDualBlock, add_assoc, ← EReal.coe_add, he, EReal.coe_add, ← add_assoc]
  exact add_le_add_left (hs.2.2 _) _

private theorem proper_admmDualBlock {f : X → EReal} {A : X →ₗ[ℝ] Y} {b y v : Y}
    (hf : IsProperFunction f) (h : v ∈ convexSubdiff (admmDualBlock f A b) y) :
    IsProperFunction (admmDualBlock f A b) :=
  ⟨fun _ => EReal.add_ne_bot_iff.mpr ⟨hf.fenchelConjugate_ne_bot _, EReal.coe_ne_bot _⟩, y, h.1⟩

namespace ADMMProblem

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  (P : ADMMProblem X Z Y)

/-- The first primal block contributes `f*(-A* y) + ⟪b,y⟫` to the dual minimization. -/
noncomputable def dualF : Y → EReal := admmDualBlock P.f P.A P.b

/-- The second primal block contributes `g*(-B* y)` and gives the first resolvent. -/
noncomputable def dualG : Y → EReal := admmDualBlock P.g P.B 0

theorem dualG_apply (y : Y) :
    P.dualG y = fenchelConjugate P.g (-P.B.toContinuousLinearMap.adjoint y) := by
  simp [dualG, admmDualBlock]

/-- The splitting variable, in terms of the unscaled multiplier. -/
noncomputable def dualPoint (s : ADMMState X Z Y) : Y := s.y - P.ρ • P.B s.z

/-- Douglas–Rachford applies the resolvents in reverse primal block order. -/
noncomputable def dualDR : Y → Y := douglasRachford (prox P.dualG P.ρ) (prox P.dualF P.ρ)

theorem convex_dualF : Convex ℝ (realEpigraph P.dualF) := convex_admmDualBlock _ _ _

theorem convex_dualG : Convex ℝ (realEpigraph P.dualG) := convex_admmDualBlock _ _ _

theorem closed_dualF : LowerSemicontinuous P.dualF := closed_admmDualBlock _ _ _

theorem closed_dualG : LowerSemicontinuous P.dualG := closed_admmDualBlock _ _ _

variable {P} {p r s t : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

/-- Hold the second block fixed in the saddle inequality. -/
theorem IsSaddle.dualF_subgradient (hp : P.IsSaddle p) :
    P.b - P.A p.x ∈ convexSubdiff P.dualF p.y := by
  refine admmDualBlock_subgradient _ P.proper_f P.convex_f P.closed_f hp.x_mem fun x hx => ?_
  have h := hp.lower ⟨x, p.z, p.y⟩ hx hp.z_mem
  simp only [value, residual, ← sub_eq_zero.mp hp.feasible, add_sub_add_right_eq_sub] at h
  linarith only [h]

/-- Hold the first block fixed in the saddle inequality. -/
theorem IsSaddle.dualG_subgradient (hp : P.IsSaddle p) :
    -P.B p.z ∈ convexSubdiff P.dualG p.y := by
  rw [← zero_sub]
  refine admmDualBlock_subgradient _ P.proper_g P.convex_g P.closed_g hp.z_mem fun z hz => ?_
  have h := hp.lower ⟨p.x, z, p.y⟩ hp.x_mem hz
  simp only [value, residual, ← sub_eq_zero.mp hp.feasible, add_sub_add_left_eq_sub] at h
  linarith only [h]

theorem IsSaddle.proper_dualF (hp : P.IsSaddle p) : IsProperFunction P.dualF :=
  proper_admmDualBlock P.proper_f hp.dualF_subgradient

theorem IsSaddle.proper_dualG (hp : P.IsSaddle p) : IsProperFunction P.dualG :=
  proper_admmDualBlock P.proper_g hp.dualG_subgradient

/-- The two subgradients cancel by primal feasibility, giving an explicit fixed point. -/
theorem IsSaddle.dual_fixedPoint (hp : P.IsSaddle p) :
    P.dualDR (P.dualPoint p) = P.dualPoint p ∧ prox P.dualG P.ρ (P.dualPoint p) = p.y := by
  apply (douglasRachford_fixedPoint_iff P.ρ_pos
    (resolvent_convexSubdiff hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos)
    (resolvent_convexSubdiff hp.proper_dualF P.convex_dualF P.closed_dualF P.ρ_pos) _ _).mpr
  rw [dualPoint, sub_right_comm, sub_self, zero_sub, smul_neg, inv_smul_smul₀ P.ρ_pos.ne', neg_neg]
  refine ⟨hp.dualG_subgradient, ?_⟩
  have h := hp.dualF_subgradient
  rwa [← sub_eq_zero.mp hp.feasible, add_sub_cancel_left] at h

/-- The saddle multiplier minimizes the sum of the two dual blocks. -/
theorem IsSaddle.dual_min (hp : P.IsSaddle p) : IsMinOn (P.dualG + P.dualF) Set.univ p.y := by
  rw [← hp.dual_fixedPoint.2]
  exact isMinOn_add_of_douglasRachford_fixedPoint hp.proper_dualG hp.proper_dualF
    P.convex_dualG P.convex_dualF P.closed_dualG P.closed_dualF P.ρ_pos hp.dual_fixedPoint.1

/-- The second minimization ensures the shadow identity at the *new* state. -/
theorem Step.prox_dualG (h : P.Step s t) : prox P.dualG P.ρ (P.dualPoint t) = t.y := by
  have hs := admmDualBlock_subgradient 0 P.proper_g P.convex_g P.closed_g
    h.z_optimality.1 h.z_optimality.2
  apply (prox_eq_iff (proper_admmDualBlock P.proper_g hs) P.convex_dualG P.closed_dualG
    P.ρ_pos _ _).mpr
  rw [dualPoint, sub_right_comm, sub_self, zero_sub, smul_neg, inv_smul_smul₀ P.ρ_pos.ne']
  rwa [zero_sub] at hs

/-- The first minimization gives the multiplier corrected to use the old second block. -/
theorem Step.prox_dualF (h : P.Step s t) :
    prox P.dualF P.ρ ((2 : ℝ) • s.y - P.dualPoint s) =
      s.y + P.ρ • (P.A t.x + P.B s.z - P.b) := by
  have hx := h.x_optimality
  rw [h.update, add_sub_assoc, ← smul_sub,
    show P.residual t - (P.B t.z - P.B s.z) = P.A t.x + P.B s.z - P.b by
      unfold residual; abel] at hx
  have hs := admmDualBlock_subgradient P.b P.proper_f P.convex_f P.closed_f hx.1 hx.2
  apply (prox_eq_iff (proper_admmDualBlock P.proper_f hs) P.convex_dualF P.closed_dualF
    P.ρ_pos _ _).mpr
  have he : (2 : ℝ) • s.y - P.dualPoint s - (s.y + P.ρ • (P.A t.x + P.B s.z - P.b)) =
      P.ρ • (P.b - P.A t.x) := by
    rw [two_smul, dualPoint, smul_sub, smul_add, smul_sub]
    abel
  rw [he, inv_smul_smul₀ P.ρ_pos.ne']
  exact hs

/-- A preceding step supplies the first shadow. No condition is imposed on the initial state. -/
theorem Step.dualDR (h : P.Step s t) (hprev : P.Step r s) :
    P.dualPoint t = P.dualDR (P.dualPoint s) := by
  rw [ADMMProblem.dualDR, douglasRachford, reflectedResolvent, hprev.prox_dualG, ← two_smul ℝ,
    h.prox_dualF, dualPoint, dualPoint, h.update, residual, smul_sub, smul_add, smul_sub, smul_add]
  abel

/-- The exact splitting orbit starts at state one, with iterate number zero. -/
theorem IsOrbit.dualPoint_eq_iterate (hu : P.IsOrbit u) (k : ℕ) :
    P.dualPoint (u (k + 1)) = P.dualDR^[k] (P.dualPoint (u 1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ← ih, (hu (k + 1)).dualDR (hu k)]

/-- The splitting variables converge to a fixed point, and the multipliers converge to
its shadow, a dual minimizer not prescribed by the reference saddle point. -/
theorem IsOrbit.tendsto_dual (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    ∃ w, P.dualDR w = w ∧ IsMinOn (P.dualG + P.dualF) Set.univ (prox P.dualG P.ρ w) ∧
      Tendsto (fun k => P.dualPoint (u k)) atTop (𝓝 w) ∧
      Tendsto (fun k => (u k).y) atTop (𝓝 (prox P.dualG P.ρ w)) := by
  obtain ⟨w, hfix, hw, hy⟩ := exists_tendsto_douglasRachford
    (isFirmlyNonexpansive_prox hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos)
    (isFirmlyNonexpansive_prox hp.proper_dualF P.convex_dualF P.closed_dualF P.ρ_pos)
    hp.dual_fixedPoint.1 (P.dualPoint (u 1))
  refine ⟨w, hfix, isMinOn_add_of_douglasRachford_fixedPoint hp.proper_dualG hp.proper_dualF
    P.convex_dualG P.convex_dualF P.closed_dualG P.closed_dualF P.ρ_pos hfix, ?_, ?_⟩
  · rw [← tendsto_add_atTop_iff_nat 1]
    exact hw.congr' (.of_forall fun k => (hu.dualPoint_eq_iterate k).symm)
  · rw [← tendsto_add_atTop_iff_nat 1]
    apply hy.congr'
    refine .of_forall fun k => ?_
    change prox P.dualG P.ρ (P.dualDR^[k] (P.dualPoint (u 1))) = (u (k + 1)).y
    rw [← hu.dualPoint_eq_iterate, (hu k).prox_dualG]

/-- Recover `B z` from the two dual limits, then `A x` from the primal residual. -/
theorem IsOrbit.tendsto_images (hu : P.IsOrbit u) (hp : P.IsSaddle p) :
    ∃ a c, a + c = P.b ∧ Tendsto (fun k => P.A (u k).x) atTop (𝓝 a) ∧
      Tendsto (fun k => P.B (u k).z) atTop (𝓝 c) := by
  obtain ⟨w, _, _, hw, hy⟩ := hu.tendsto_dual hp
  let c := P.ρ⁻¹ • (prox P.dualG P.ρ w - w)
  have hz : Tendsto (fun k => P.B (u k).z) atTop (𝓝 c) := by
    simpa only [dualPoint, sub_sub_cancel, inv_smul_smul₀ P.ρ_pos.ne'] using
      (hy.sub hw).const_smul P.ρ⁻¹
  refine ⟨P.b - c, c, sub_add_cancel _ _, ?_, hz⟩
  simpa only [residual, sub_add_cancel, zero_add, add_sub_cancel_right] using
    ((hu.tendsto_residual hp).add_const P.b).sub hz

omit [FiniteDimensional ℝ X] in
private theorem tendsto_of_injective {A : X →ₗ[ℝ] Y} {x : ℕ → X} {a : Y}
    (hA : Function.Injective A) (h : Tendsto (fun k => A (x k)) atTop (𝓝 a)) :
    ∃ p, Tendsto x atTop (𝓝 p) := by
  obtain ⟨L, hL⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hA)
  have he (p : X) : L (A p) = p := LinearMap.congr_fun hL p
  refine ⟨L a, ?_⟩
  simpa only [Function.comp_def, he] using (L.continuous_of_finiteDimensional.tendsto a).comp h

/-- Injectivity of `A` alone suffices for convergence of the first block. -/
theorem IsOrbit.tendsto_x_of_injective (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hA : Function.Injective P.A) : ∃ x, Tendsto (fun k => (u k).x) atTop (𝓝 x) := by
  obtain ⟨_, _, _, hx, _⟩ := hu.tendsto_images hp
  exact tendsto_of_injective hA hx

/-- Injectivity of `B` alone suffices for convergence of the second block. -/
theorem IsOrbit.tendsto_z_of_injective (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (hB : Function.Injective P.B) : ∃ z, Tendsto (fun k => (u k).z) atTop (𝓝 z) := by
  obtain ⟨_, _, _, _, hz⟩ := hu.tendsto_images hp
  exact tendsto_of_injective hB hz

end ADMMProblem
end Optimlib
