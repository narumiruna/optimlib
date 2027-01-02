module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SharedMeasurements

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Submodule ℝ E}

/-- Drmač and Saibaba, arXiv:1704.06606, Proposition 4.4. -/
theorem affine_error (G : E →L[ℝ] F) (A : U ≃L[ℝ] F) (h : ∀ u : U, A u = G u)
    (z₀ z : E) :
    let z' := z₀ + (A.symm (G z - G z₀) : E)
    z' - z₀ ∈ U ∧ G z' = G z ∧ (∀ x, x - z₀ ∈ U → G x = G z → x = z') ∧
    ‖z' - z‖ ≤ (1 + ‖(A.symm : F →L[ℝ] U)‖ * ‖G‖) *
      Metric.infDist z {x | x - z₀ ∈ U} := by
  intro z'
  have hm : z' - z₀ ∈ U := by
    rw [show z' - z₀ = (A.symm (G z - G z₀) : E) by simp [z']]
    exact Subtype.property _
  have hz : G z' = G z := by
    unfold z'
    rw [map_add, ← h, A.apply_symm_apply, add_sub_cancel]
  refine ⟨hm, hz, ?_, ?_⟩
  · intro x hx he
    have t : A ⟨x-z₀, hx⟩ = A ⟨z'-z₀, hm⟩ := by
      rw [h, h]
      simp [he, hz]
    exact sub_left_inj.mp (congrArg Subtype.val (A.injective t))
  let c := 1 + ‖(A.symm : F →L[ℝ] U)‖ * ‖G‖
  have hc : 0 < c := by unfold c; positivity
  refine (div_le_iff₀' hc).mp (le_of_not_gt fun hlt => ?_)
  obtain ⟨x, hx, hdist⟩ := (Metric.infDist_lt_iff ⟨z', hm⟩).mp hlt
  have hu : z' - x ∈ U := by
    rw [← sub_sub_sub_cancel_right z' x z₀]
    exact U.sub_mem hm hx
  have hA : A ⟨z'-x, hu⟩ = G (z-x) := by rw [h]; simp [hz]
  have hnorm : ‖z' - x‖ ≤ ‖(A.symm : F →L[ℝ] U)‖ * (‖G‖ * ‖z-x‖) := by
    change ‖(⟨z'-x, hu⟩ : U)‖ ≤ _
    rw [← A.symm_apply_apply (⟨z'-x, hu⟩ : U), hA]
    exact ((A.symm : F →L[ℝ] U).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (G.le_opNorm _) (norm_nonneg _))
  rw [dist_eq_norm, lt_div_iff₀' hc] at hdist
  unfold c at hdist
  have ht := dist_triangle_right z' z x
  simp only [dist_eq_norm] at ht
  linarith only [hnorm, hdist, ht]

end Optimlib.SharedMeasurements
