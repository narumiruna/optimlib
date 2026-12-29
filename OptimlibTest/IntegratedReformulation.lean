/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! A single nearest-point problem, with a conic lift and a shifted quadratic objective. -/

set_option autoImplicit false

namespace Optimlib.Examples

open Set

/-- The SOC height records distance, not the squared or shifted QP cost. -/
theorem soc_projection_reformulation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (K : ProperCone ℝ H) (b : H) :
    let S := (K : Set H)
    let I := ContinuousLinearMap.id ℝ H
    let p := coneProjection K b
    let r := ‖p - b‖
    let T := socResidualEpigraph I b S
    minimizers Prod.snd T = {(p, r)} ∧
    Prod.fst '' minimizers Prod.snd T = minimizers (quadraticObjective I b) S ∧
    optimalValue Prod.snd T = ↑r ∧
    optimalValue (halfSquaredDist b) S = ↑(r ^ 2 / 2 : ℝ) ∧
    optimalValue (quadraticObjective I b) S = ↑(r ^ 2 / 2 - ‖b‖ ^ 2 / 2 : ℝ) := by
  intro S I p r T
  have hp : p ∈ minimizers (fun y => ‖y - b‖) S := by
    rw [minimizers_norm_sub_eq_halfSquaredDist]
    exact (mem_minimizers_iff_coneProjection K b p).mpr rfl
  obtain ⟨hv, _, hs, hq⟩ := optimalValues_of_mem_minimizers_norm_sub hp
  refine ⟨?_, ?_, (optimalValue_socResidualEpigraph I b S).trans hv, hs, hq⟩
  · ext ⟨y, t⟩
    rw [mem_minimizers_socResidualEpigraph_iff]
    change (y ∈ minimizers (fun z => ‖z - b‖) S ∧ t = ‖y - b‖) ↔ _
    rw [minimizers_norm_sub_eq_halfSquaredDist, mem_minimizers_iff_coneProjection K,
      mem_singleton_iff, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩⟩
  · rw [show T = _ from socResidualEpigraph_eq I b S, ← minimizers_norm_sub_eq_quadraticObjective]
    exact image_fst_minimizers_epigraph (fun z => ‖z - b‖) S

/-- Both coordinates are active in the cost but only the first is clipped.
The three optimal values are 3, 9/2, and -2. -/
theorem soc_projection_scale :
    let b : EuclideanSpace ℝ (Fin 2) := !₂[-3, 2]
    let S := (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
    let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let T := socResidualEpigraph I b S
    minimizers Prod.snd T = {(!₂[0, 2], 3)} ∧
    optimalValue Prod.snd T = (↑(3 : ℝ) : EReal) ∧
    optimalValue (halfSquaredDist b) S = (↑(9 / 2 : ℝ) : EReal) ∧
    optimalValue (quadraticObjective I b) S = (↑(-2 : ℝ) : EReal) := by
  intro b S I T
  have hp : coneProjection (nonnegOrthant (Fin 2)) b = !₂[0, 2] := by
    rw [coneProjection_nonnegOrthant]
    ext i
    change (b i)⁺ = _
    fin_cases i <;> norm_num [b, posPart_def]
  have hr : ‖!₂[0, 2] - b‖ = 3 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, b]
  have hb : ‖b‖ ^ 2 = 13 := by norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, b]
  obtain ⟨hm, _, hv, hs, hq⟩ := soc_projection_reformulation (nonnegOrthant (Fin 2)) b
  rw [hp, hr] at hm hv hs hq
  refine ⟨hm, hv, ?_, ?_⟩
  · norm_num at hs
    exact hs
  · rw [hb] at hq
    norm_num at hq
    exact hq

end Optimlib.Examples

#print axioms Optimlib.Examples.soc_projection_reformulation
#print axioms Optimlib.Examples.soc_projection_scale
