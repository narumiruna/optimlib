/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Public checks for most violated halfspace corrections

The positive orthant has Hoffman constant and row norms equal to one. The rate
certificate applies to either choice at a tie, not to a fixed unviolated row.
-/

set_option autoImplicit false

open Metric
open scoped RealInnerProductSpace

namespace Optimlib.Examples.HalfspaceCorrection

open Mixed

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def B : Plane →L[ℝ] Plane := -ContinuousLinearMap.id ℝ Plane

private theorem consistent : {p | B p ≤ 0}.Nonempty := ⟨0, (map_zero B).le⟩

/-- The two outward normals are the *negative* coordinate vectors. -/
theorem orthant_normal (i : Fin 2) : rowNormal B i = EuclideanSpace.single i (-1) := by
  apply ext_inner_right ℝ
  intro x
  rw [inner_rowNormal, EuclideanSpace.inner_single_left]
  simp [B]

/-- Both denominators in the correction formula are one. -/
theorem orthant_norm (i : Fin 2) : ‖rowNormal B i‖ = 1 := by
  rw [orthant_normal, EuclideanSpace.single, PiLp.norm_single]
  norm_num

/-- An update exists at every point, with no tie-breaking convention. -/
theorem orthant_update (x : Plane) : ∃ y, HalfspaceCorrection B 0 x y :=
  exists_halfspaceCorrection consistent x

private theorem violation_apply (x : Plane) (i : Fin 2) : (B x)⁺ i = max (-x i) 0 := rfl

private theorem step {x y : Plane} (i : Fin 2) (hi : x i < 0) (hmin : ∀ j, x i ≤ x j)
    (he : ∀ j, y j = if j = i then 0 else x j) : HalfspaceCorrection B 0 x y := by
  have hv : (B x - 0)⁺ i = -x i := by
    rw [sub_zero, violation_apply, max_eq_left (neg_nonneg.mpr hi.le)]
  have hm : MostViolated B 0 x i := by
    rw [MostViolated, hv, sub_zero]
    refine ⟨neg_pos.mpr hi, fun j => ?_⟩
    rw [violation_apply]
    exact max_le (neg_le_neg (hmin j)) (neg_nonneg.mpr hi.le)
  refine .inr ⟨i, hm, rowNormal_ne_zero_of_pos consistent hm.1, ?_⟩
  rw [correctRow, hv, orthant_norm, orthant_normal]
  ext j
  rw [he, PiLp.sub_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
  by_cases hj : j = i
  · subst j
    simp
  · simp [hj]

/-- From `(-2,-1)` correct the first row, then the second row. -/
theorem two_steps :
    HalfspaceCorrection B 0 !₂[-2, -1] !₂[0, -1] ∧ HalfspaceCorrection B 0 !₂[0, -1] 0 := by
  refine ⟨step 0 ?_ ?_ ?_, step 1 ?_ ?_ ?_⟩ <;> norm_num [Fin.forall_fin_two]

/-- A tie at `(-1,-1)` admits two distinct successors. -/
theorem tied_rows :
    HalfspaceCorrection B 0 !₂[-1, -1] !₂[0, -1] ∧
      HalfspaceCorrection B 0 !₂[-1, -1] !₂[-1, 0] ∧ (!₂[0, -1] : Plane) ≠ !₂[-1, 0] := by
  refine ⟨step 0 ?_ ?_ ?_, step 1 ?_ ?_ ?_, ?_⟩ <;> norm_num [Fin.forall_fin_two, PiLp.ext_iff]

/-- A feasible point cannot move. Its distance to a different feasible point,
here the origin, cannot contract by a factor smaller than one. -/
theorem feasible_fixed :
    let x : Plane := !₂[1, 2]
    (∀ y, HalfspaceCorrection B 0 x y ↔ y = x) ∧
      ∀ q : ℝ, q < 1 → ¬ ‖x - 0‖ ^ 2 ≤ q * ‖x - 0‖ ^ 2 := by
  intro x
  have hx : B x ≤ 0 := by
    intro i
    fin_cases i <;> norm_num [B, x]
  refine ⟨fun _ => halfspaceCorrection_iff_of_le hx, fun q hq => ?_⟩
  norm_num [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, x]
  linarith

/-- For a zero row with negative right-hand side, the positive violation alone
does not imply that an update exists. -/
theorem inconsistent_zero_row :
    let C : ℝ →L[ℝ] Plane := 0
    let d : Plane := !₂[-1, 0]
    MostViolated C d 0 0 ∧ ¬ ∃ y, HalfspaceCorrection C d 0 y := by
  intro C d
  refine ⟨by norm_num [MostViolated, Fin.forall_fin_two, posPart_apply, -posPart_neg, C, d], ?_⟩
  rintro ⟨y, ⟨h, _⟩ | ⟨i, _, hn, _⟩⟩
  · have h0 := h 0
    norm_num [C, d] at h0
  · apply hn
    apply ext_inner_right ℝ
    intro x
    rw [inner_rowNormal, inner_zero_left]
    rfl

/-- Projection to the orthant attains the violation norm. The reverse bound
uses the operator norm of `-I` and the empty equality block. -/
theorem orthant_distance (x : Plane) : infDist x {p | B p ≤ 0} = ‖(B x - 0)⁺‖ := by
  apply le_antisymm
  · have hx : x⁺ ∈ {p | B p ≤ 0} := neg_nonpos.mpr (posPart_nonneg x)
    refine (infDist_le_dist_of_mem hx).trans_eq ?_
    rw [dist_eq_norm, norm_sub_rev, sub_zero]
    change ‖x⁺ - x‖ = ‖(-x)⁺‖
    have he : x⁺ - x = x⁻ := by
      calc
        x⁺ - x = x⁺ - (x⁺ - x⁻) := by rw [posPart_sub_negPart]
        _ = x⁻ := sub_sub_cancel _ _
    rw [he, posPart_neg]
  · have hne : (polyhedron B 0 (0 : Plane →L[ℝ] EuclideanSpace ℝ Empty) 0).Nonempty :=
      ⟨0, (map_zero B).le, rfl⟩
    have h := violation_le_infDist hne x
    rw [violation_zero_eq, show ‖B‖ = 1 by simp [B, ContinuousLinearMap.norm_id]] at h
    simpa [polyhedron] using h

/-- Repeatedly correcting the satisfied first row at `(1,-1)` would stay
infeasible at distance one. This is not a legal most violated row step. -/
theorem fixed_row_stalls :
    let x : Plane := !₂[1, -1]
    B x 0 < 0 ∧ correctRow B 0 x 0 = x ∧ infDist x {p | B p ≤ 0} = 1 ∧
      ¬ HalfspaceCorrection B 0 x x := by
  intro x
  refine ⟨by norm_num [B, x], ?_, ?_, ?_⟩
  · rw [correctRow, orthant_norm, sub_eq_self]
    norm_num [violation_apply, x]
  · rw [orthant_distance]
    norm_num [EuclideanSpace.norm_eq, Fin.sum_univ_two, violation_apply, x]
  · rw [halfspaceCorrection_self_iff]
    intro h
    have h1 := h 1
    norm_num [B, x] at h1

private noncomputable def path : ℕ → Plane
  | 0 => !₂[-2, -1]
  | 1 => !₂[0, -1]
  | _ => 0

/-- A complete trajectory with two nonzero corrections and a feasible tail. -/
theorem path_legal (n : ℕ) : HalfspaceCorrection B 0 (path n) (path (n + 1)) := by
  match n with
  | 0 => exact two_steps.1
  | 1 => exact two_steps.2
  | k + 2 => exact halfspaceCorrection_self_iff.mpr (map_zero B).le

private theorem bound (x : Plane) : infDist x {p | B p ≤ 0} ≤ 1 * ‖(B x - 0)⁺‖ := by
  rw [orthant_distance, one_mul]

private theorem factor : correctionFactor (Fintype.card (Fin 2)) 1 1 = 2 / 3 := by
  norm_num [correctionFactor]

private theorem initial : infDist (path 0) {p | B p ≤ 0} ^ 2 = 5 := by
  rw [orthant_distance, norm_posPart_sq]
  norm_num [path, B, Fin.sum_univ_two]

/-- With `m = 2`, `H = M = 1`, the certified squared-distance ratio is `2/3`. -/
theorem path_rate (n : ℕ) : infDist (path n) {p | B p ≤ 0} ^ 2 ≤ (2 / 3 : ℝ) ^ n * 5 := by
  have h := halfspaceCorrection_infDist_sq_le_geometric consistent zero_lt_one le_rfl bound
    (fun i => (orthant_norm i).le) path_legal n
  rwa [factor, initial] at h

/-- The logarithmic certificate guarantees distance at most one after four steps.
The explicit trajectory reaches the orthant sooner. -/
theorem path_tolerance (n : ℕ) (hn : 4 ≤ n) : infDist (path n) {p | B p ≤ 0} ≤ 1 := by
  apply halfspaceCorrection_infDist_le_epsilon consistent zero_lt_one le_rfl bound
    (fun i => (orthant_norm i).le) path_legal zero_lt_one
  refine le_trans ?_ hn
  rw [factor, correctionSteps]
  split
  · rw [initial, Nat.ceil_le, div_le_iff_of_neg (Real.log_neg (by norm_num) (by norm_num)),
      ← Real.pow_le_iff_le_log (by norm_num) (by norm_num)]
    norm_num
  · exact Nat.zero_le _

/-- One factor from Hoffman's theorem covers every translation of the orthant. -/
theorem shifted_rate :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ (d : Plane) (u : ℕ → Plane),
      (∀ k, HalfspaceCorrection B d (u k) (u (k + 1))) → ∀ n,
        infDist (u n) {p | B p ≤ d} ^ 2 ≤ q ^ n * infDist (u 0) {p | B p ≤ d} ^ 2 := by
  obtain ⟨_, _, hq, h⟩ := exists_halfspaceCorrection_rate B
  refine ⟨_, hq, fun d u hs => ?_⟩
  have hne : {p | B p ≤ d}.Nonempty := ⟨-d, by simp [B]⟩
  exact (h d hne u hs).1

end Optimlib.Examples.HalfspaceCorrection

#print axioms Optimlib.Mixed.MostViolated
#print axioms Optimlib.Mixed.exists_mostViolated
#print axioms Optimlib.Mixed.MostViolated.norm_posPart_sq_le
#print axioms Optimlib.Mixed.rowNormal
#print axioms Optimlib.Mixed.inner_rowNormal
#print axioms Optimlib.Mixed.norm_rowNormal_le
#print axioms Optimlib.Mixed.rowNormal_ne_zero_of_pos
#print axioms Optimlib.Mixed.correctRow
#print axioms Optimlib.Mixed.HalfspaceCorrection
#print axioms Optimlib.Mixed.exists_halfspaceCorrection
#print axioms Optimlib.Mixed.halfspaceCorrection_iff_of_le
#print axioms Optimlib.Mixed.halfspaceCorrection_self_iff
#print axioms Optimlib.Mixed.norm_correctRow_sub_sq_le
#print axioms Optimlib.Mixed.correctionFactor
#print axioms Optimlib.Mixed.correctionFactor_mem_Ioo
#print axioms Optimlib.Mixed.HalfspaceCorrection.infDist_sq_le
#print axioms Optimlib.Mixed.correctionSteps
#print axioms Optimlib.Mixed.halfspaceCorrection_infDist_sq_le_geometric
#print axioms Optimlib.Mixed.halfspaceCorrection_infDist_le_epsilon
#print axioms Optimlib.Mixed.exists_halfspaceCorrection_rate

#print axioms Optimlib.Examples.HalfspaceCorrection.orthant_normal
#print axioms Optimlib.Examples.HalfspaceCorrection.orthant_norm
#print axioms Optimlib.Examples.HalfspaceCorrection.orthant_update
#print axioms Optimlib.Examples.HalfspaceCorrection.two_steps
#print axioms Optimlib.Examples.HalfspaceCorrection.tied_rows
#print axioms Optimlib.Examples.HalfspaceCorrection.feasible_fixed
#print axioms Optimlib.Examples.HalfspaceCorrection.inconsistent_zero_row
#print axioms Optimlib.Examples.HalfspaceCorrection.orthant_distance
#print axioms Optimlib.Examples.HalfspaceCorrection.fixed_row_stalls
#print axioms Optimlib.Examples.HalfspaceCorrection.path_legal
#print axioms Optimlib.Examples.HalfspaceCorrection.path_rate
#print axioms Optimlib.Examples.HalfspaceCorrection.path_tolerance
#print axioms Optimlib.Examples.HalfspaceCorrection.shifted_rate
