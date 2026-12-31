import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples.InexactSOCCP

noncomputable section

local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "X" => PiLp 2 (fun _ : Unit => WithLp 2 (ℝ × E))

def shift (x : X) : X := x + socAxisPoint E 1

def start : PenaltyState X := ⟨socAxisPoint E 1, 1/4, 1, 1/4⟩

theorem strong : IsStronglyMonotoneOn Set.univ shift 1 := by
  intro x _ y _
  simp [shift]

theorem lip : LipschitzWith 1 shift := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp [shift, dist_eq_norm]

theorem original_limit :
    Tendsto (fun k : ℕ =>
      socAxisPoint E ((-3 + Real.sqrt (1 + 8 * ((1/2 : ℝ) ^ k / 4) ^ 2)) / 4))
      atTop (𝓝 (socAxisPoint E (-1/2))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num)
  let f (a : ℝ) := socAxisPoint E ((-3 + Real.sqrt (1 + 8 * (a / 4) ^ 2)) / 4)
  have hf : Continuous f := by
    unfold f socAxisPoint
    fun_prop
  have he : f 0 = socAxisPoint E (-1/2) := by norm_num [f]
  rw [← he]
  exact (hf.tendsto 0).comp h

theorem initial_residual : socPenaltyResidual shift start.x = 1 := by
  have hz (i : Unit) : coneProjection (secondOrderCone E) (-(socAxisPoint E 1 i)) = 0 := by
    rw [coneProjection_secondOrderCone_eq_socPosPart, socPosPart_of_neg_mem]
    simp [socAxisPoint]
  simp only [start, socPenaltyResidual, shift, PiLp.add_apply, sub_add_cancel_left, hz, sub_zero]
  simp [socAxisPoint, Finset.sup'_const]

def trajectory := start.run shift 1 1 (1/2)

theorem reaches_tolerance :
    ∃ n, 0 < n ∧ PenaltyState.StopsAt shift (1/2) (1/4) trajectory n := by
  obtain ⟨n, hn⟩ := PenaltyState.stops_of_stronglyMonotone strong lip one_pos (by norm_num)
    (s := start) (by norm_num [start, PenaltyState.Valid]) (ε := 1/4) (by norm_num) (1/2)
  refine ⟨n, Nat.pos_of_ne_zero ?_, hn⟩
  rintro rfl
  have h : socPenaltyResidual shift start.x < 1/4 := hn.2
  norm_num [initial_residual] at h

theorem work_le (n : ℕ) (budget : ℕ → ℕ)
    (hb : ∀ k < n, let t := trajectory k
      penaltyInnerFactor 1 1 t.α ^ budget k * ‖penaltyInnerMap shift t.μ t.α t.x‖ ≤ t.η) :
    ∑ k ∈ Finset.range n, (trajectory k).count shift 1 1 ≤ ∑ k ∈ Finset.range n, budget k :=
  PenaltyState.inner_work_le (F := shift) (s := start) (τ := 1/2) (L := 1) one_pos
    (by norm_num) (by norm_num [start, PenaltyState.Valid]) n budget hb

theorem approximate_power_solves {σ : ℝ} (hσ : 0 < σ) {a m η : ℕ → ℝ} {x : ℕ → X}
    (ha : Tendsto a atTop atTop) (hm : ∀ k, 0 < m k)
    (hc : Tendsto (fun k => a k * m k ^ (2 * σ)) atTop (𝓝 0))
    (he : Tendsto η atTop (𝓝 0))
    (hx : ∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing shift (m k) (a k) σ (η k) (x k)) :
    Tendsto x atTop (𝓝 0) := by
  refine tendsto_of_sqrtPowerPenalty (by norm_num) one_lt_two hσ lip.continuous.continuousAt
    strong.uniformBlockP ?_ ha hm hc he hx
  intro i
  simp [shift, socAxisPoint, socComplementaritySet]

end

end Optimlib.Examples.InexactSOCCP

#print axioms Optimlib.Examples.InexactSOCCP.original_limit
#print axioms Optimlib.Examples.InexactSOCCP.initial_residual
#print axioms Optimlib.Examples.InexactSOCCP.reaches_tolerance
#print axioms Optimlib.Examples.InexactSOCCP.work_le
#print axioms Optimlib.Examples.InexactSOCCP.approximate_power_solves
