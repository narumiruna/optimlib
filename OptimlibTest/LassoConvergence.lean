import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.LassoConvergence

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K] (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r t : ℝ}

theorem empty_penalty :
    IsPolyhedralFunction (lassoPenalty 0 : EuclideanSpace ℝ Empty → EReal) :=
  isPolyhedralFunction_lassoPenalty Empty le_rfl

theorem negative_weight :
    ¬ IsPolyhedralFunction (lassoPenalty (-1) : EuclideanSpace ℝ (Fin 1) → EReal) := by
  intro h
  let v : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hc := convex_realEpigraph_coe_iff.mp h.convex
  have he := hc.2 (mem_univ v) (mem_univ (-v))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hv : VectorNorm.l1 (Fin 1) v = 1 := by
    change ∑ i, |v i| = 1
    norm_num [v]
  norm_num [smul_neg, hv] at he

variable [DecidableEq ι]

theorem zero_constant (hr : 0 < r) {p : EuclideanSpace ℝ ι}
    (hp : IsMinOn (lassoObjective B b r) univ p) (j : ι) :
    lassoGapRateConstant B b r 0 = 0 ∧
    (j ∈ lassoScreened B b r p ↔ |⟪B (EuclideanSpace.single j 1), B p - b⟫| < r) := by
  have hD : lassoGapRateConstant B b r 0 = 0 := by simp [lassoGapRateConstant]
  refine ⟨hD, fun h => (le_lassoScreeningScore B b hr p hp j).trans_lt h, fun hj => ?_⟩
  exact mem_lassoScreened_of_geometric B b hr hp (q := 1 / 2) (k := 0) (by constructor <;> norm_num)
    (le_refl 0) (by simp) j (by simp [hD, sub_pos.mpr hj])

theorem zero_column (hr : 0 < r) (w : EuclideanSpace ℝ ι) (j : ι)
    (hj : B (EuclideanSpace.single j 1) = 0) : j ∈ lassoScreened B b r w := by
  obtain ⟨p, hp⟩ := exists_lasso_minimizer B b hr
  exact mem_lassoScreened_of_geometric B b hr hp (q := 1 / 2) (k := 0) (by constructor <;> norm_num)
    (sub_nonneg.mpr (isMinOn_univ_iff.mp hp w)) (by simp) j (by simpa [hj] using hr)

theorem gap_and_screen {x : ℕ → EuclideanSpace ℝ ι} (hr : 0 < r) (ht : 0 < t)
    (hLt : ‖B‖ ^ 2 * t ≤ 1)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k)) :
    ∃ p, IsMinOn (lassoObjective B b r) univ p ∧ ∃ q ∈ Ioo (0 : ℝ) 1,
      (∀ k, lassoScaledGap B b r (x k) ≤ lassoGapRateConstant B b r
        (lassoObjective B b r (x 0) - lassoObjective B b r p) * Real.sqrt q ^ k) ∧
      ∀ᶠ k in atTop, lassoScreened B b r (x k) =
        {j | |⟪B (EuclideanSpace.single j 1), B p - b⟫| < r} := by
  obtain ⟨p, hp, α, _, hq, hrate⟩ := lasso_proximalGradient_rate B b hr ht hLt hstep
  have he := sub_nonneg.mpr (isMinOn_univ_iff.mp hp (x 0))
  refine ⟨p, hp, _, hq, fun k => lassoScaledGap_le_geometric B b hr hp hq he (hrate k).1,
    eventually_lassoScreened_eq B b hr hp ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun k => sub_nonneg.mpr (isMinOn_univ_iff.mp hp (x k))) (fun k => (hrate k).1)
  simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.1.le hq.2).mul_const
    (lassoObjective B b r (x 0) - lassoObjective B b r p)

#print axioms isPolyhedralFunction_lassoPenalty
#print axioms lassoGapRateConstant
#print axioms lassoScaledGap_le_geometric
#print axioms mem_lassoScreened_of_geometric
#print axioms lasso_proximalGradient_rate
#print axioms empty_penalty
#print axioms negative_weight
#print axioms zero_constant
#print axioms zero_column
#print axioms gap_and_screen

end Optimlib.Examples.LassoConvergence
