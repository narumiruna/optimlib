/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# A boundary minimizer by splitting, extragradient and semismooth Newton

All methods use the same squared distance and the same Lorentz cone. Only the
Newton residual uses the full unit step, outside the extragradient range.
-/

set_option autoImplicit false

open Filter Topology Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.IntegratedSplittingVI

local notation "E" => WithLp 2 (ℝ × ℝ)
local notation "H" => WithLp 2 (ℝ × E)
local notation "K" => secondOrderCone E
local notation "D" => (secondOrderCone E : Set H)

noncomputable def p : H := WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0))

theorem boundary : ‖p.snd‖ = p.fst := by
  norm_num [p, WithLp.prod_norm_eq_of_L2]

theorem feasible : p ∈ K := boundary.le

noncomputable def field (x : H) : H := (2 : ℝ) • (x - p)

noncomputable def cost (x : H) : ℝ := ‖x - p‖ ^ 2

theorem qp (x : H) :
    quadraticObjective ((2 : ℝ) • ContinuousLinearMap.id ℝ H) ((2 : ℝ) • p) x + ‖p‖ ^ 2 =
      cost x := by
  change 1 / 2 * ⟪(2 : ℝ) • x, x⟫ - ⟪(2 : ℝ) • p, x⟫ + ‖p‖ ^ 2 = ‖x - p‖ ^ 2
  rw [real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_sub_sq_real, real_inner_comm p x]
  ring

theorem unique : minimizers cost D = {p} := by
  ext x
  constructor
  · intro hx
    have h := hx.2 feasible
    simpa [cost, sq_nonpos_iff, sub_eq_zero] using h
  · rintro rfl
    exact ⟨feasible, fun _ _ => by simp [cost]⟩

theorem qp_unique :
    minimizers (quadraticObjective ((2 : ℝ) • ContinuousLinearMap.id ℝ H)
      ((2 : ℝ) • p)) D = {p} := by
  rw [← unique]
  ext x
  simp only [minimizers, mem_ofPred_eq, IsMinOn, IsMinFilter, Filter.eventually_principal,
    ← qp, add_le_add_iff_right]

theorem vi_iff (x : H) : IsVISolution D field x ↔ x = p := by
  constructor
  · intro hx
    have h := hx.2 p feasible
    rw [field, real_inner_smul_left, ← neg_sub x p, inner_neg_right,
      real_inner_self_eq_norm_sq] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖x - p‖]))
  · rintro rfl
    exact ⟨feasible, by simp [field]⟩

theorem complementary (x : H) : (x, field x) ∈ socComplementaritySet E ↔ x = p :=
  (isVISolution_secondOrderCone_iff field x).symm.trans (vi_iff x)

theorem merit : minimizers (fun x => socFBMerit x (field x)) univ = {p} := by
  have hz : socFBMerit p (field p) = 0 :=
    (socFBMerit_eq_zero_iff _ _).mpr ((complementary p).mpr rfl)
  ext x
  exact (mem_minimizers_socFBMerit_iff id field ⟨p, hz⟩ x).trans (complementary x)

noncomputable def g (x : H) : EReal := cost x

theorem split_solution (x : H) : IsMinOn (convexIndicator D + g) univ x ↔ x = p := by
  have hp : (convexIndicator D + g) p = 0 := by
    simp [convexIndicator_of_mem feasible, g, cost]
  constructor
  · intro hx
    have h := (hx (mem_univ p)).trans_eq hp
    by_cases hD : x ∈ D
    · simpa only [Pi.add_apply, convexIndicator_of_mem hD, zero_add, g, EReal.coe_nonpos,
        cost, sq_nonpos_iff, norm_eq_zero, sub_eq_zero] using h
    · rw [Pi.add_apply, convexIndicator_of_notMem hD, g,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at h
      exact (not_le.mpr EReal.zero_lt_top h).elim
  · rintro rfl y _
    change (convexIndicator D + g) p ≤ (convexIndicator D + g) y
    rw [hp, Pi.add_apply, g]
    by_cases hy : y ∈ D
    · rw [convexIndicator_of_mem hy, zero_add]
      exact EReal.coe_nonneg.mpr (sq_nonneg _)
    · rw [convexIndicator_of_notMem hy, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

theorem shadow {t : ℝ} (ht : 0 < t) (z : H) :
    Tendsto (fun n => prox (convexIndicator D) t
      ((douglasRachford (prox (convexIndicator D) t) (prox g t))^[n] z)) atTop (𝓝 p) := by
  have he : realEpigraph (convexIndicator D) = D ×ˢ Ici (0 : ℝ) := by
    ext ⟨x, r⟩
    by_cases hx : x ∈ D
    · simp [realEpigraph, hx]
    · simp [realEpigraph, hx, EReal.coe_ne_top]
  have hcg : Convex ℝ (realEpigraph g) := by
    have hc := (convexOn_quadraticObjective (Q := (2 : ℝ) • ContinuousLinearMap.id ℝ H)
      (fun u => by
        change 0 ≤ ⟪(2 : ℝ) • u, u⟫
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        positivity) ((2 : ℝ) • p)).add_const
        (‖p‖ ^ 2)
    simpa only [realEpigraph, g, EReal.coe_le_coe_iff, mem_univ, true_and, Pi.add_apply, qp] using
      hc.convex_epigraph
  have hct : Continuous g :=
    continuous_coe_real_ereal.comp (show Continuous cost by unfold cost; fun_prop)
  have hcd : Convex ℝ (realEpigraph (convexIndicator D)) := by
    rw [he]
    exact (K).convex.prod (convex_Ici _)
  have hld : LowerSemicontinuous (convexIndicator D) := by
    rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
    exact (K).isClosed.prod isClosed_Ici
  obtain ⟨x, hx, Hx⟩ := douglasRachford_prox_tendsto_of_isMinOn
    (isProperFunction_convexIndicator_iff.mpr ⟨p, feasible⟩)
    ⟨fun _ => EReal.coe_ne_bot _, p, EReal.coe_ne_top _⟩ hcd hcg hld hct.lowerSemicontinuous ht
    ⟨p, by rw [effectiveDomain_convexIndicator]; exact feasible, EReal.coe_ne_top _,
      hct.continuousAt⟩ ((split_solution p).mpr rfl) z
  rwa [← (split_solution x).mp hx]

theorem extragradient_limit {x : H} (hx : x ∈ D) :
    Tendsto (fun n =>
      (extragradient ⟨p, feasible⟩ (K).isClosed (K).convex field (1/4))^[n] x) atTop (𝓝 p) := by
  have hdiff (u v : H) : field u - field v = (2 : ℝ) • (u - v) := by
    rw [field, field, ← smul_sub, sub_sub_sub_cancel_right]
  have hm : IsStronglyMonotoneOn D field 0 := by
    intro u _ v _
    rw [hdiff, real_inner_smul_left, real_inner_self_eq_norm_sq, zero_mul]
    positivity
  have hl : LipschitzOnWith 2 field D := by
    refine LipschitzOnWith.of_dist_le_mul fun u _ v _ => ?_
    norm_num [dist_eq_norm, hdiff, norm_smul]
  obtain ⟨q, hq, hu, _⟩ := extragradient_tendsto ⟨p, feasible⟩ (K).isClosed (K).convex
    hm hl (t := 1/4) (by norm_num) (by norm_num) ((vi_iff p).mpr rfl) hx
  rwa [(vi_iff q).mp hq] at hu

theorem input (x : H) : x - (1 : ℝ) • field x = (2 : ℝ) • p - x := by
  unfold field
  module

theorem residual (x : H) :
    naturalResidual ⟨p, feasible⟩ (K).isClosed (K).convex field 1 x =
      x - coneProjection K ((2 : ℝ) • p - x) := by
  rw [naturalResidual_cone, input]

theorem bounds {V : H →L[ℝ] H} (hV : V ∈ clarkeJacobian (coneProjection K) p) :
    (∀ d, 0 ≤ ⟪V d, d⟫) ∧ (ContinuousLinearMap.id ℝ H + V).IsInvertible ∧
      ‖(ContinuousLinearMap.id ℝ H + V).inverse‖ ≤ 1 :=
  ⟨fun d => (sq_nonneg _).trans
    ((isFirmlyNonexpansive_coneProjection K).clarkeJacobian_bound hV d),
    (isFirmlyNonexpansive_coneProjection K).id_add_clarkeJacobian hV⟩

noncomputable def jac := clarkeJacobian (coneProjection K)
noncomputable def models := naturalResidualFamily jac field 1
noncomputable def R := naturalResidual ⟨p, feasible⟩ (K).isClosed (K).convex field 1

theorem root : R p = 0 :=
  (naturalResidual_eq_zero_iff _ _ _ one_pos field p).mpr ((vi_iff p).mpr rfl)

theorem newton :
    ∃ r C, SemismoothNewtonQuadraticBall R models p r C :=
  naturalResidual_double_newton_local_quadratic feasible (stronglySemismoothAt_socProjection p)
    (stronglySemismoothAt_socProjection p).lipschitz.clarkeJacobian_family
    (fun _ => Set.Subset.rfl) (fun _ hV => (bounds hV).2.1)

theorem all_selections :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ x ∈ Metric.closedBall p r,
      (∃ u A, u 0 = x ∧ IsSemismoothNewtonOrbit R models u A) ∧
      ∀ u A, u 0 = x → IsSemismoothNewtonOrbit R models u A →
        Tendsto u atTop (𝓝 p) ∧ ∀ k, dist (u (k+1)) p ≤ C * dist (u k) p ^ 2 := by
  obtain ⟨r, C, h⟩ := newton
  refine ⟨r, C, h.radius_pos, h.C_pos, fun x hx =>
    ⟨h.toSemismoothNewtonBall.exists_orbit hx, ?_⟩⟩
  rintro u A rfl hu
  exact ⟨h.toSemismoothNewtonBall.tendsto hu hx, h.dist_succ_le_sq hu hx⟩

/-- The sign of the axial perturbation reverses at the projection input. -/
theorem axial {t : ℝ} (ht : 0 < t) (hs : t < 1) :
    let d : H := WithLp.toLp 2 (t, 0)
    let z := (2 : ℝ) • p - (p + d)
    let w := (2 : ℝ) • p - (p - d)
    (-‖z.snd‖ < z.fst ∧ z.fst < ‖z.snd‖) ∧ ‖w.snd‖ < w.fst := by
  intro d z w
  have hz : z = p - d := by unfold z; module
  have hw : w = p + d := by unfold w; module
  rw [hz, hw]
  change (-‖p.snd - (0 : E)‖ < p.fst - t ∧ p.fst - t < ‖p.snd - (0 : E)‖) ∧
    ‖p.snd + (0 : E)‖ < p.fst + t
  rw [sub_zero, add_zero, boundary, show p.fst = 1 from rfl]
  constructor
  · constructor <;> linarith
  · linarith

/-- Orthogonal motion enters the mixed region even though it is tangent at the base. -/
theorem transverse {t : ℝ} (ht : t ≠ 0) :
    let d : H := WithLp.toLp 2 (0, WithLp.toLp 2 (0, t))
    let z := (2 : ℝ) • p - (p + d)
    (-‖z.snd‖ < z.fst ∧ z.fst < ‖z.snd‖) := by
  intro d z
  have hz : z = p - d := by unfold z; module
  rw [hz]
  have h1 : (p - d).fst = 1 := sub_zero (1 : ℝ)
  rw [h1]
  constructor
  · linarith [norm_nonneg (p - d).snd]
  · simp only [WithLp.prod_norm_eq_of_L2]
    change 1 < Real.sqrt (‖(1 : ℝ) - 0‖ ^ 2 + ‖(0 : ℝ) - t‖ ^ 2)
    rw [Real.lt_sqrt (by norm_num), sub_zero, norm_one, zero_sub, norm_neg, Real.norm_eq_abs,
      sq_abs]
    linarith [sq_pos_of_ne_zero ht]

end Optimlib.Examples.IntegratedSplittingVI

#print axioms Optimlib.IsFirmlyNonexpansive.fderiv_bound
#print axioms Optimlib.IsFirmlyNonexpansive.clarkeJacobian_bound
#print axioms Optimlib.IsFirmlyNonexpansive.bJacobian_bound
#print axioms Optimlib.IsFirmlyNonexpansive.id_add_clarkeJacobian
#print axioms Optimlib.Examples.IntegratedSplittingVI.p
#print axioms Optimlib.Examples.IntegratedSplittingVI.boundary
#print axioms Optimlib.Examples.IntegratedSplittingVI.feasible
#print axioms Optimlib.Examples.IntegratedSplittingVI.field
#print axioms Optimlib.Examples.IntegratedSplittingVI.cost
#print axioms Optimlib.Examples.IntegratedSplittingVI.qp
#print axioms Optimlib.Examples.IntegratedSplittingVI.unique
#print axioms Optimlib.Examples.IntegratedSplittingVI.qp_unique
#print axioms Optimlib.Examples.IntegratedSplittingVI.vi_iff
#print axioms Optimlib.Examples.IntegratedSplittingVI.complementary
#print axioms Optimlib.Examples.IntegratedSplittingVI.merit
#print axioms Optimlib.Examples.IntegratedSplittingVI.g
#print axioms Optimlib.Examples.IntegratedSplittingVI.split_solution
#print axioms Optimlib.Examples.IntegratedSplittingVI.shadow
#print axioms Optimlib.Examples.IntegratedSplittingVI.extragradient_limit
#print axioms Optimlib.Examples.IntegratedSplittingVI.input
#print axioms Optimlib.Examples.IntegratedSplittingVI.residual
#print axioms Optimlib.Examples.IntegratedSplittingVI.bounds
#print axioms Optimlib.Examples.IntegratedSplittingVI.jac
#print axioms Optimlib.Examples.IntegratedSplittingVI.models
#print axioms Optimlib.Examples.IntegratedSplittingVI.R
#print axioms Optimlib.Examples.IntegratedSplittingVI.root
#print axioms Optimlib.Examples.IntegratedSplittingVI.newton
#print axioms Optimlib.Examples.IntegratedSplittingVI.all_selections
#print axioms Optimlib.Examples.IntegratedSplittingVI.axial
#print axioms Optimlib.Examples.IntegratedSplittingVI.transverse
