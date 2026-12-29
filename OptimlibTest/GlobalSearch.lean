/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

open GlobalSearch

/-- Sampling only the midpoint of `[-1,1]` still bounds the minimum of `-x`. -/
theorem globalSearch_singleton_net :
    let f := fun x : ℝ => -x
    let S := Set.Icc (-1 : ℝ) 1
    ∃ z ∈ minimizers f {0}, ↑(f z - 1) ≤ optimalValue f S ∧ optimalValue f S ≤ f z ∧
      0 ≤ f z - f 1 ∧ f z - f 1 ≤ 1 := by
  intro f S
  have h : IsFeasibleNet S {0} 1 := by
    refine ⟨Set.finite_singleton _, Set.singleton_subset_iff.mpr (by norm_num [S]), fun x hx => ?_⟩
    exact ⟨0, rfl, by simpa [Real.dist_eq] using abs_le.mpr hx⟩
  have hf : LipschitzOnWith 1 f S := LipschitzWith.id.neg.lipschitzOnWith
  have hp : (1 : ℝ) ∈ minimizers f S := ⟨by norm_num [S], fun _ hx => neg_le_neg hx.2⟩
  obtain ⟨z, hz⟩ := h.exists_best ⟨1, hp.1⟩ f
  obtain ⟨hl, hu⟩ := h.optimalValue_bounds hf hz
  exact ⟨z, hz, by simpa using hl, hu, by simpa using h.gap hf hz hp⟩

/-- Four subdivisions per coordinate in a square give sixteen distinct samples.
The closed cells cover even the unsampled upper corner. -/
theorem globalSearch_square_grid :
    (grid (Fin 2) 0 1 4).ncard = 16 ∧
    IsFeasibleNet (box (Fin 2) 0 1) (grid (Fin 2) 0 1 4) (1 / 4) ∧
    (fun _ : Fin 2 => (1 : ℝ)) ∈ ⋃ j : Fin 2 → Fin 4, cell 0 1 j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [grid_ncard _ zero_lt_one (by decide), Fintype.card_fin]
    norm_num
  · simpa [spacing] using grid_isFeasibleNet (Fin 2) zero_le_one (show 0 < 4 by decide)
  · rw [iUnion_cell _ zero_le_one (by decide)]
    exact ⟨fun _ => zero_le_one, le_rfl⟩

/-- The Lipschitz bound is sharp. The best corner passes the gap test, but the
upper face improves its value by exactly the allowed tolerance. -/
theorem globalSearch_tolerance_not_exact :
    let f := fun x : Fin 2 → ℝ => -x 0
    let S := box (Fin 2) 0 1
    let z := corner 0 1 (fun _ : Fin 2 => (3 : Fin 4))
    z ∈ minimizers f (grid (Fin 2) 0 1 4) ∧
    CanStop f S z (cellLower (n := 4) f 0 1 1) (1 / 4) ∧
    ↑(f z - 1 / 4) ≤ optimalValue f S ∧ optimalValue f S ≤ f z ∧
    optimalValue f S = ↑(f z - 1 / 4) ∧ z ∉ minimizers f S := by
  intro f S z
  have hf : LipschitzOnWith 1 f S :=
    (LipschitzWith.eval (X := fun _ : Fin 2 => ℝ) 0).neg.lipschitzOnWith
  have hz : z ∈ minimizers f (grid (Fin 2) 0 1 4) := by
    refine ⟨Set.mem_range_self _, isMinOn_iff.mpr ?_⟩
    rintro _ ⟨j, rfl⟩
    have h : ((j 0).val : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (j 0).isLt
    norm_num [z, f, corner, spacing]
    linarith
  have hn : 0 < 4 := by decide
  have hs := grid_canStop (L := 1) zero_le_one hn (show (0 : ℝ) < 1 / 4 by norm_num)
    (by norm_num) hz
  obtain ⟨hl, hu⟩ := grid_stop_bounds zero_le_one hn hf hs
  have hp : (fun _ : Fin 2 => (1 : ℝ)) ∈ S := ⟨fun _ => zero_le_one, le_rfl⟩
  refine ⟨hz, hs, hl, hu, le_antisymm ((optimalValue_le f hp).trans ?_) hl, fun hm => ?_⟩
  · apply EReal.coe_le_coe
    norm_num [f, z, corner, spacing]
  · have h := hm.2 hp
    norm_num [f, z, corner, spacing] at h

/-- The cubic `t²(1-t)` has a stationary local minimum at zero, but takes value
`-4` at `2`. Global search at tolerance one eventually certifies a better point. -/
theorem globalSearch_stationary_not_global :
    let f := fun x : Fin 1 → ℝ => (x 0) ^ 2 * (1 - x 0)
    let S := box (Fin 1) (-1) 2
    (0 : Fin 1 → ℝ) ∈ localMinimizers f S ∧
    HasFDerivAt f (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 ∧ (0 : Fin 1 → ℝ) ∉ minimizers f S ∧
    ∃ L, LipschitzOnWith L f S ∧ ∃ k : ℕ, ∀ m ≥ k,
      ∃ z ∈ minimizers f (grid (Fin 1) (-1) 2 (2 ^ m)),
        CanStop f S z (cellLower (n := 2 ^ m) f (-1) 2 L) 1 ∧ f z < f 0 := by
  intro f S
  have hmin : IsLocalMin f 0 := by
    have h : ContinuousAt (fun x : Fin 1 → ℝ => x 0) 0 := (continuous_apply _).continuousAt
    filter_upwards [h.eventually_lt continuousAt_const (show (0 : Fin 1 → ℝ) 0 < 1 by simp)]
      with x hx
    simpa [f] using mul_nonneg (sq_nonneg (x 0)) (sub_nonneg.mpr hx.le)
  have hd : ContDiff ℝ 1 f := by unfold f; fun_prop
  have hd0 := (hd.differentiable one_ne_zero 0).hasFDerivAt
  have hp : (fun _ : Fin 1 => (2 : ℝ)) ∈ S := ⟨fun _ => by norm_num, le_rfl⟩
  refine ⟨⟨⟨fun _ => by norm_num, fun _ => by norm_num⟩, hmin.isLocalMinOn S⟩,
    hd0.congr_fderiv (hmin.hasFDerivAt_eq_zero hd0), fun hm => ?_, ?_⟩
  · have h := hm.2 hp
    norm_num [f] at h
  · obtain ⟨L, hL⟩ : ∃ L, LipschitzOnWith L f S :=
      hd.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    obtain ⟨k, hk⟩ := exists_dyadic_stop (by norm_num) hL zero_lt_one
    refine ⟨L, hL, k, fun m hm => ?_⟩
    obtain ⟨z, hz, hs, hl, -⟩ := hk m hm
    have h := EReal.coe_le_coe_iff.mp (hl.trans (optimalValue_le f hp))
    refine ⟨z, hz, hs, ?_⟩
    norm_num [f] at h ⊢
    linarith

end Optimlib.Examples

#print axioms Optimlib.GlobalSearch.CanStop
#print axioms Optimlib.GlobalSearch.CanStop.optimalValue_bounds
#print axioms Optimlib.GlobalSearch.IsFeasibleNet
#print axioms Optimlib.GlobalSearch.IsFeasibleNet.exists_best
#print axioms Optimlib.GlobalSearch.IsFeasibleNet.optimalValue_bounds
#print axioms Optimlib.GlobalSearch.IsFeasibleNet.gap
#print axioms Optimlib.GlobalSearch.box
#print axioms Optimlib.GlobalSearch.box_nonempty
#print axioms Optimlib.GlobalSearch.spacing
#print axioms Optimlib.GlobalSearch.spacing_nonneg
#print axioms Optimlib.GlobalSearch.corner
#print axioms Optimlib.GlobalSearch.cell
#print axioms Optimlib.GlobalSearch.grid
#print axioms Optimlib.GlobalSearch.corner_mem_cell
#print axioms Optimlib.GlobalSearch.cell_subset_box
#print axioms Optimlib.GlobalSearch.iUnion_cell
#print axioms Optimlib.GlobalSearch.grid_ncard_le
#print axioms Optimlib.GlobalSearch.grid_ncard
#print axioms Optimlib.GlobalSearch.dist_corner_le
#print axioms Optimlib.GlobalSearch.grid_isFeasibleNet
#print axioms Optimlib.GlobalSearch.exists_grid_gap
#print axioms Optimlib.GlobalSearch.cellLower
#print axioms Optimlib.GlobalSearch.cellLower_le
#print axioms Optimlib.GlobalSearch.grid_stop_bounds
#print axioms Optimlib.GlobalSearch.grid_canStop
#print axioms Optimlib.GlobalSearch.exists_dyadic_stop
#print axioms Optimlib.Examples.globalSearch_singleton_net
#print axioms Optimlib.Examples.globalSearch_square_grid
#print axioms Optimlib.Examples.globalSearch_tolerance_not_exact
#print axioms Optimlib.Examples.globalSearch_stationary_not_global
