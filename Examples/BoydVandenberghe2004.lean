/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
Boyd and Vandenberghe, Convex Optimization (2004).
-/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.BoydVandenberghe2004

/-- §3.2.5. -/
theorem eliminate_square (x : ℝ) :
    partialValue (fun p : ℝ × ℝ => p.1 ^ 2 + (p.2 - p.1) ^ 2) univ x =
      (↑(x ^ 2) : EReal) := by
  unfold partialValue
  refine le_antisymm ((optimalValue_le _ (x := x) (by trivial)).trans ?_)
    (le_optimalValue_iff.mpr fun y _ => EReal.coe_le_coe (le_add_of_nonneg_right (sq_nonneg _)))
  simp

section Epigraph

variable {X ι κ : Type*} (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ)

/-- §4.1.3, (4.11). -/
theorem epigraph_value :
    optimalValue Prod.snd {p : X × ℝ | ((∀ i, g i p.1 ≤ 0) ∧ (∀ j, h j p.1 = 0)) ∧
      f p.1 ≤ p.2} =
    optimalValue f {x | (∀ i, g i x ≤ 0) ∧ ∀ j, h j x = 0} :=
  optimalValue_epigraph f {z | (∀ i, g i z ≤ 0) ∧ ∀ j, h j z = 0}

theorem epigraph_solution (x : X) (t : ℝ) :
    (x, t) ∈ minimizers Prod.snd {p : X × ℝ | ((∀ i, g i p.1 ≤ 0) ∧
      (∀ j, h j p.1 = 0)) ∧ f p.1 ≤ p.2} ↔
    x ∈ minimizers f {z | (∀ i, g i z ≤ 0) ∧ ∀ j, h j z = 0} ∧ t = f x :=
  mem_minimizers_epigraph_iff f {z | (∀ i, g i z ≤ 0) ∧ ∀ j, h j z = 0} x t

end Epigraph

/-- §4.3.2, (4.32)–(4.33). -/
theorem fractional_boundary :
    let T := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 = 1}
    (1, 0) ∈ minimizers Prod.snd T ∧ ∀ x : ℝ, 0 ≤ x → (0 : ℝ) < 1 / (x + 1) := by
  refine ⟨⟨⟨zero_le_one, le_rfl, add_zero 1⟩, isMinOn_iff.mpr fun p hp => hp.2.1⟩, ?_⟩
  intro x hx
  positivity

section Geometry

variable {I H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : I → H) (b : I → ℝ)

/-- §4.3.1 and §8.5.1. -/
theorem chebyshev_feasible :
    {p : H × ℝ | 0 ≤ p.2 ∧ Metric.closedBall p.1 p.2 ⊆ {z | ∀ i, ⟪a i, z⟫ ≤ b i}} =
    {p : H × ℝ | 0 ≤ p.2 ∧ ∀ i, ⟪a i, p.1⟫ + p.2 * ‖a i‖ ≤ b i} :=
  inscribedBallFeasible_halfspaceIntersection a b

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- §4.4.2. -/
theorem robust_ellipsoid_feasible [CompleteSpace H] [CompleteSpace E] (P : I → E →L[ℝ] H) :
    {x : H | ∀ i, ∀ u ∈ Metric.closedBall (0 : E) 1, ⟪a i + P i u, x⟫ ≤ b i} =
    {x : H | ∀ i, WithLp.toLp 2 (b i - ⟪a i, x⟫, (P i).adjoint x) ∈ secondOrderCone E} := by
  ext x
  refine forall_congr' fun i => ?_
  simpa only [one_smul] using robustAffineBall_iff_soc (a i) (P i) x (b i) zero_le_one

/-- §6.1.1. -/
theorem residual_soc (A : E →L[ℝ] H) (z : H) (S : Set E) :
    optimalValue Prod.snd {p : E × ℝ | p.1 ∈ S ∧
      WithLp.toLp 2 (p.2, A p.1 - z) ∈ secondOrderCone H} =
      optimalValue (fun x => ‖A x - z‖) S :=
  optimalValue_socResidualEpigraph A z S

/-- §8.1.1. -/
theorem distance_scales [CompleteSpace H] (S : Set H) (hne : S.Nonempty) (hcl : IsClosed S)
    (hc : Convex ℝ S) (z : H) :
    ∃ p ∈ S, optimalValue (fun x => ‖x - z‖) S = ↑‖p - z‖ ∧
      optimalValue (fun x => ‖x - z‖ ^ 2) S = ↑(‖p - z‖ ^ 2 : ℝ) ∧
      optimalValue (halfSquaredDist z) S = ↑(‖p - z‖ ^ 2 / 2 : ℝ) := by
  obtain ⟨p, hp, _⟩ := existsUnique_minimizer_norm_sub z hne hcl hc
  obtain ⟨h₁, h₂, h₃, _⟩ := optimalValues_of_mem_minimizers_norm_sub hp
  exact ⟨p, hp.1, h₁, h₂, h₃⟩

end Geometry

section Entropy

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Example 3.25. -/
theorem boundary_distribution {p : EuclideanSpace ℝ ι} (hp : p ∈ probabilitySimplex ι)
    (i : ι) (hi : p i = 0) :
    ¬ ∃ y, (⟪p, y⟫ : EReal) - (logSumExp y : EReal) =
      fenchelConjugate (fun z => (logSumExp z : EReal)) p := by
  rw [fenchelConjugate_logSumExp_attained_iff hp]
  exact fun h => (h i).ne' hi

/-- §7.2. -/
theorem maximum_entropy {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a : ι → H) (b u : H) (hm : ∑ i, softmax (momentScores a u) i • a i = b) :
    let p := softmax (momentScores a u)
    IsMaxOn (fun q => -negEntropy q) (momentSimplex a b) p ∧
    -negEntropy p = logSumExp (momentScores a u) - ⟪u, b⟫ := by
  intro p
  obtain ⟨he, hv⟩ := maximumEntropy_certificate a b u hm
  have hp : p ∈ minimizers negEntropy (momentSimplex a b) := by rw [he]; exact rfl
  exact ⟨isMaxOn_iff.mpr fun _ hq => neg_le_neg (hp.2 hq), by rw [show negEntropy p = _ from hv,
    neg_sub]⟩

end Entropy

/-- §4.5. -/
theorem gp_minimum {ι κ τ : Type*} [Fintype ι] (P : GeometricProgram ι κ τ)
    {x : ι → ℝ} (hx : x ∈ minimizers P.objective.eval P.feasible) :
    Real.log ∘ x ∈ minimizers P.objective.logEval P.logFeasible ∧
      optimalValue P.objective.logEval P.logFeasible =
        (Real.log (P.objective.eval x) : EReal) :=
  ⟨(P.log_mem_logMinimizers_iff hx.1.1).mpr hx,
    P.optimalValue_log_of_pos (P.objective.eval_pos hx.1.1)
      (mem_minimizers_iff_optimalValue.mp hx).2⟩

/-- Example 5.2. -/
theorem water_filling {ι : Type*} [Fintype ι] [Nonempty ι] (α : ι → ℝ)
    (hα : ∀ i, 0 < α i) :
    ∃ w : ℝ, ∑ i, WaterFilling.allocation α w i = 1 ∧
      IsMaxOn (fun x : EuclideanSpace ℝ ι => ∑ i, Real.log (α i + x i))
        (probabilitySimplex ι) (WaterFilling.allocation α w) := by
  obtain ⟨w, hw, _⟩ := WaterFilling.existsUnique_level hα
  exact ⟨w, hw, ((WaterFilling.maximizer_iff hα hw).mpr rfl).2⟩

/-- §8.4. -/
theorem translated_ball {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : EuclideanSpace ℝ ι) :
    Ellipsoid.outerSet 1 (-d) = Ellipsoid.innerSet 1 d ∧
      Ellipsoid.innerSet 1 d = Metric.closedBall d 1 := by
  have h : Ellipsoid.innerSet 1 d = Metric.closedBall d 1 := by
    ext x
    simp [Ellipsoid.innerSet, Metric.mem_closedBall, dist_eq_norm]
  refine ⟨?_, h⟩
  rw [h]
  ext x
  simp [Ellipsoid.outerSet, Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]

/-- §9.6. -/
theorem dikin_endpoint :
    localNorm (negLogHessian 1) (-1) = 1 ∧ (1 + -1 : ℝ) ∉ Ioi 0 := by
  norm_num [localNorm_negLogHessian zero_lt_one]

/-- §11.2–11.5. -/
theorem central_and_near {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {K : ProperCone ℝ E} {φ : E → ℝ} {H : E → E →L[ℝ] E} {ν t : ℝ}
    (h : ConicBarrier K φ H ν) {A : E →L[ℝ] F} {b : F} {c x : E}
    (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) :
    let μ := 1 / t
    let gap := ⟪c, x⟫ - ⟪b, pathDual A c φ H t x⟫
    (pathDecrement A c φ H t x = 0 → gap = ν * μ) ∧ gap ≤ 9 * ν * μ / 8 := by
  intro μ gap
  constructor
  · intro he
    rw [show gap = ν / t from (h.exact_center hA hx.mem hx.eq hx.weight he).2]
    ring
  · have hb := (h.iterate_gap hA hx 0).2
    simp only [pathGap, pathPoint, pathWeight, pow_zero, one_mul] at hb
    exact hb.trans (by unfold μ; right; ring)

theorem barrier_parameters (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    ConicBarrier (nonnegOrthant ι) lpLogBarrier lpBarrierHessian (Fintype.card ι) ∧
    ConicBarrier (secondOrderCone E) socLogBarrier socLogBarrierHessian 2 ∧
    ConicBarrier (positiveSemidefiniteCone ι) SymmetricMatrix.negLogDet
      SymmetricMatrix.logDetHessian (Fintype.card ι) :=
  ⟨orthantBarrier ι, socLogBarrier_conicBarrier E, conicBarrier_negLogDet ι⟩

end Optimlib.BoydVandenberghe2004

#print axioms Optimlib.BoydVandenberghe2004.eliminate_square
#print axioms Optimlib.BoydVandenberghe2004.epigraph_value
#print axioms Optimlib.BoydVandenberghe2004.epigraph_solution
#print axioms Optimlib.BoydVandenberghe2004.fractional_boundary
#print axioms Optimlib.BoydVandenberghe2004.chebyshev_feasible
#print axioms Optimlib.BoydVandenberghe2004.robust_ellipsoid_feasible
#print axioms Optimlib.BoydVandenberghe2004.residual_soc
#print axioms Optimlib.BoydVandenberghe2004.distance_scales
#print axioms Optimlib.BoydVandenberghe2004.boundary_distribution
#print axioms Optimlib.BoydVandenberghe2004.maximum_entropy
#print axioms Optimlib.BoydVandenberghe2004.translated_ball
#print axioms Optimlib.BoydVandenberghe2004.dikin_endpoint
#print axioms Optimlib.BoydVandenberghe2004.gp_minimum
#print axioms Optimlib.BoydVandenberghe2004.water_filling
#print axioms Optimlib.BoydVandenberghe2004.central_and_near
#print axioms Optimlib.BoydVandenberghe2004.barrier_parameters
