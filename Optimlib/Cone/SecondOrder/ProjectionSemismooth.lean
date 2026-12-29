/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ProjectionDerivative
public import Optimlib.Cone.SecondOrder.SpectralSemismooth

/-!
# Strong semismoothness of the second-order cone projection

The scalar positive part has zero radial remainder locally, even at the kink.
Transfer the estimate to both spectral values, including repeated ones.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib

private theorem rightDerivative_max_zero (x d : ℝ) :
    HasRightDerivative (fun s : ℝ => max s 0) x d
      (if 0 < x then d else if x < 0 then 0 else max d 0) := by
  have h : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (tendsto_const_nhds (x := x)).add (ht.smul_const d)
  apply tendsto_const_nhds.congr'
  split_ifs with hp hn
  · filter_upwards [eventually_mem_nhdsWithin, tendsto_const_nhds.eventually_lt h hp]
      with t (ht : 0 < t) ht'
    rw [max_eq_left ht'.le, max_eq_left hp.le, add_sub_cancel_left, inv_smul_smul₀ ht.ne']
  · filter_upwards [h.eventually_lt tendsto_const_nhds hn] with t ht
    rw [max_eq_right ht.le, max_eq_right hn.le, sub_self, smul_zero]
  · have hx : x = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [hx, zero_add, max_self, sub_zero, smul_eq_mul]
    rw [eq_inv_mul_iff_mul_eq₀ ht.ne', mul_max_of_nonneg _ _ ht.le, mul_zero]

/-- The scalar positive part is strongly semismooth at every real input. -/
theorem stronglySemismoothAt_max_zero (x : ℝ) :
    StronglySemismoothAt (fun s : ℝ => max s 0) x := by
  have hl := locallyLipschitzAt_of_lipschitzWith (LipschitzWith.id.max_const 0) x
  have hd : RightDifferentiableAt (fun s : ℝ => max s 0) x :=
    fun d => ⟨_, rightDerivative_max_zero x d⟩
  refine (stronglySemismoothAt_iff_rightDerivative hl hd).mpr ⟨1, one_pos, ?_⟩
  have h : ∀ᶠ y in 𝓝 x, (0 < x → 0 < y) ∧ (x < 0 → y < 0) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · filter_upwards [gt_mem_nhds hx] with y hy using ⟨fun h => (hx.not_gt h).elim, fun _ => hy⟩
    · simp
    · filter_upwards [lt_mem_nhds hx] with y hy using ⟨fun _ => hy, fun h => (hx.not_gt h).elim⟩
  filter_upwards [h] with y hy v hv
  have he : v = max y 0 - max x 0 := by
    rw [tendsto_nhds_unique hv (rightDerivative_max_zero y (y - x))]
    split_ifs with hp hn
    · have hx : 0 ≤ x := not_lt.mp fun h => hp.not_gt (hy.2 h)
      rw [max_eq_left hp.le, max_eq_left hx]
    · have hx : x ≤ 0 := not_lt.mp fun h => hn.not_gt (hy.1 h)
      rw [max_eq_right hn.le, max_eq_right hx, sub_self]
    · have hx : x = 0 := le_antisymm (not_lt.mp (mt hy.1 hp)) (not_lt.mp (mt hy.2 hn))
      rw [hx, max_self, sub_zero, sub_zero]
  simp only [id_eq, he, sub_self, norm_zero, one_mul, sq_nonneg]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The metric projection onto a finite-dimensional SOC is strongly semismooth everywhere. -/
theorem stronglySemismoothAt_socProjection (x : V) :
    StronglySemismoothAt (coneProjection (secondOrderCone E)) x := by
  rw [funext (coneProjection_secondOrderCone_eq_socPosPart (E := E))]
  exact stronglySemismoothAt_socSpectralMap_iff.mpr
    ⟨stronglySemismoothAt_max_zero _, stronglySemismoothAt_max_zero _⟩

/-- The explicit right derivative at the displaced point gives a quadratic error bound. -/
theorem socProjectionDirectionalDeriv_quadratic (x : V) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x,
      ‖coneProjection (secondOrderCone E) y - coneProjection (secondOrderCone E) x -
        socProjectionDirectionalDeriv y (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  have h := stronglySemismoothAt_socProjection x
  obtain ⟨C, hC, he⟩ := (stronglySemismoothAt_iff_rightDerivative h.lipschitz h.directional).mp h
  refine ⟨C, hC, ?_⟩
  filter_upwards [he] with y hy using hy _ (tendsto_socProjection_slope y _)

end Optimlib
