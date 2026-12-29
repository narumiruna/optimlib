/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Strict and limiting penalty weights, LP gap and the quadratic obstruction -/

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples.ExactPenalty

section HalfLine

local notation "B" => Mixed.innerRows (fun _ : Unit => (1 : ℝ))
local notation "A" => (0 : ℝ →L[ℝ] EuclideanSpace ℝ Empty)
local notation "P" => Mixed.polyhedron B 0 A 0
local notation "R" => Mixed.violation B 0 A 0
local notation "cost" => (fun x : ℝ => -x)
local notation "F" => Mixed.penaltyObjective B 0 A 0 cost

/-- There is one inequality row and no equality rows. -/
theorem halfLine_violation (x : ℝ) : R x = max x 0 := by
  rw [Mixed.violation_zero_eq, ← sq_eq_sq₀ (norm_nonneg _) (le_max_right x 0), Mixed.norm_posPart_sq]
  simp [Mixed.innerRows_apply]

theorem halfLine_feasible : P = Set.Iic 0 := by
  ext x
  rw [← Mixed.violation_eq_zero_iff, halfLine_violation, max_eq_right_iff, Set.mem_Iic]

/-- Clipping to the nonpositive half-line gives the explicit Hoffman constant `1`. -/
theorem halfLine_hoffman (x : ℝ) : ∃ p ∈ P, ‖x - p‖ ≤ 1 * R x := by
  rw [halfLine_feasible, halfLine_violation, one_mul]
  rcases le_total x 0 with hx | hx
  · exact ⟨x, hx, by simp [max_eq_right hx]⟩
  · exact ⟨0, Set.mem_Iic.mpr le_rfl, by simp [max_eq_left hx, Real.norm_of_nonneg hx]⟩

theorem halfLine_constrained : optimalValue cost P = 0 ∧ minimizers cost P = {0} := by
  rw [halfLine_feasible]
  have h₀ : (0 : ℝ) ∈ minimizers cost (Set.Iic 0) :=
    ⟨Set.mem_Iic.mpr le_rfl, isMinOn_iff.mpr fun _ hy => neg_le_neg (Set.mem_Iic.mp hy)⟩
  refine ⟨by simpa using (mem_minimizers_iff_optimalValue.mp h₀).2, ?_⟩
  ext x
  rw [Set.mem_singleton_iff]
  exact ⟨fun hx => neg_injective (eq_of_mem_minimizers hx h₀), fun h => h ▸ h₀⟩

/-- Above `L H = 1`, the only penalized minimizer is the feasible optimum. -/
theorem above_threshold {r : ℝ} (hr : 1 < r) :
    optimalValue (F r) Set.univ = 0 ∧ minimizers (F r) Set.univ = {0} := by
  have hf : LipschitzWith 1 cost := LipschitzWith.id.neg
  have h : ((1 : ℝ≥0) : ℝ) * 1 < r := by simpa using hr
  rw [Mixed.optimalValue_penalty hf halfLine_hoffman h.le,
    Mixed.minimizers_penalty hf halfLine_hoffman h]
  exact halfLine_constrained

/-- At the threshold all nonnegative points tie for the minimum, including infeasible points. -/
theorem at_threshold :
    optimalValue (F 1) Set.univ = 0 ∧ minimizers (F 1) Set.univ = Set.Ici 0 ∧
      (∀ x ∈ Set.Ici (0 : ℝ), F 1 x = 0) ∧ (1 : ℝ) ∉ P := by
  have hf : LipschitzWith 1 cost := LipschitzWith.id.neg
  have hv : optimalValue (F 1) Set.univ = 0 :=
    (Mixed.optimalValue_penalty hf halfLine_hoffman (by simp)).trans halfLine_constrained.1
  have hz (x : ℝ) : F 1 x = 0 ↔ 0 ≤ x := by
    rw [Mixed.penaltyObjective, halfLine_violation, one_mul, neg_add_eq_zero, eq_comm, max_eq_left_iff]
  refine ⟨hv, ?_, fun x hx => (hz x).mpr hx, by simp [halfLine_feasible]⟩
  ext x
  rw [mem_minimizers_iff_optimalValue, and_iff_right (Set.mem_univ x), hv, eq_comm,
    ← EReal.coe_zero, EReal.coe_eq_coe_iff, hz, Set.mem_Ici]

/-- Below the threshold, positive points yield arbitrarily negative costs. -/
theorem below_threshold {r : ℝ} (hr : r < 1) :
    optimalValue (F r) Set.univ = ⊥ ∧ minimizers (F r) Set.univ = ∅ := by
  have hv : optimalValue (F r) Set.univ = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨a, _, ha⟩ := EReal.lt_iff_exists_real_btwn.mp h
    let x := (|a| + 1) / (1 - r)
    have hd := sub_pos.mpr hr
    have hx : 0 ≤ x := by unfold x; positivity
    have he : x * (1 - r) = |a| + 1 := div_mul_cancel₀ _ hd.ne'
    have hlt := ha.trans_le (optimalValue_le (F r) (Set.mem_univ x))
    rw [EReal.coe_lt_coe_iff, Mixed.penaltyObjective, halfLine_violation, max_eq_left hx] at hlt
    linarith only [hlt, he, neg_le_abs a]
  refine ⟨hv, Set.eq_empty_of_forall_notMem fun x hx => ?_⟩
  exact EReal.coe_ne_bot _ ((mem_minimizers_iff_optimalValue.mp hx).2.symm.trans hv)

/-- At weight two the infeasible point `1` has gap one. A repair preserves the tolerance. -/
theorem repair_tolerance :
    (1 : ℝ) ∉ P ∧ (F 2 1 : EReal) = optimalValue (F 2) Set.univ + (1 : ℝ) ∧
      ∃ p ∈ P, -p ≤ F 2 1 ∧ ((-p : ℝ) : EReal) ≤ optimalValue cost P + (1 : ℝ) := by
  have hf : LipschitzWith 1 cost := LipschitzWith.id.neg
  have he : (F 2 1 : EReal) = optimalValue (F 2) Set.univ + (1 : ℝ) := by
    rw [(above_threshold (by norm_num : (1 : ℝ) < 2)).1, Mixed.penaltyObjective, halfLine_violation]
    norm_num
  exact ⟨by simp [halfLine_feasible], he,
    Mixed.exists_feasible_of_penalty_le hf halfLine_hoffman (by norm_num) he.le⟩

/-- The Lipschitz cost `1/(1+|x|)` approaches zero only at infinity. The strict penalty
still preserves the finite infimum and the empty minimizer set. -/
theorem unattained_infimum :
    let f := fun x : ℝ => 1 / (1 + |x|)
    let g := Mixed.penaltyObjective B 0 A 0 f 2
    optimalValue f P = 0 ∧ optimalValue g Set.univ = 0 ∧
      minimizers f P = ∅ ∧ minimizers g Set.univ = ∅ := by
  intro f g
  have hf : LipschitzWith 1 f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    have h₁ : 0 < 1 + |x| := by positivity
    have h₂ : 0 < 1 + |y| := by positivity
    simp only [Real.dist_eq, NNReal.coe_one, one_mul, f]
    rw [div_sub_div _ _ h₁.ne' h₂.ne', one_mul, mul_one, add_sub_add_left_eq_sub, abs_div,
      abs_of_pos (mul_pos h₁ h₂), div_le_iff₀ (mul_pos h₁ h₂)]
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm y x]
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_right (abs_nonneg _)))
  have hpos (x : ℝ) : 0 < f x := by unfold f; positivity
  have hv : optimalValue f P = 0 := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x _ => EReal.coe_nonneg.mpr (hpos x).le)
    by_contra! h
    obtain ⟨r, hr, hlt⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hr' := EReal.coe_pos.mp hr
    have hx : -r⁻¹ ∈ P := by rw [halfLine_feasible, Set.mem_Iic]; exact neg_nonpos.mpr (by positivity)
    have hh := EReal.coe_lt_coe_iff.mp (hlt.trans_le (optimalValue_le f hx))
    unfold f at hh
    rw [abs_neg, abs_of_pos (inv_pos.mpr hr'), lt_div_iff₀ (by positivity),
      mul_add, mul_one, mul_inv_cancel₀ hr'.ne'] at hh
    linarith
  have hm : minimizers f P = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun x hx => ?_
    exact (EReal.coe_pos.mpr (hpos x)).ne (hv.symm.trans (mem_minimizers_iff_optimalValue.mp hx).2)
  have hr : ((1 : ℝ≥0) : ℝ) * 1 < 2 := by norm_num
  exact ⟨hv, (Mixed.optimalValue_penalty hf halfLine_hoffman hr.le).trans hv,
    hm, (Mixed.minimizers_penalty hf halfLine_hoffman hr).trans hm⟩

end HalfLine

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- For an LP with no equality rows the violation of `(-3,4)` is three, not five.
Every uniform repair bound for this orthant must have constant at least one. -/
theorem lp_orthant_repair :
    let A := (0 : Plane →L[ℝ] EuclideanSpace ℝ Empty)
    let S := lpFeasible A 0
    let x : Plane := !₂[-3, 4]
    S = Set.Ici 0 ∧ x ∉ S ∧ ‖(-x)⁺‖ = 3 ∧
      ∃ H : ℝ, 1 ≤ H ∧ ∀ y : Plane, ∃ p ∈ S, ‖y - p‖ ≤ H * ‖(-y)⁺‖ := by
  intro A S x
  have hS : S = Set.Ici 0 := by
    rw [show S = _ from lpFeasible_eq_polyhedron A 0]
    ext y
    change -y ≤ 0 ∧ (0 : EuclideanSpace ℝ Empty) = 0 ↔ 0 ≤ y
    simp
  have hx : x ∉ S := by
    intro hh
    have h : 0 ≤ x 0 := (mem_lpFeasible_iff.mp hh).2 0
    norm_num [x] at h
  have hr : ‖(-x)⁺‖ = 3 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3), Mixed.norm_posPart_sq]
    norm_num [x, Fin.sum_univ_two]
  obtain ⟨H, _, h⟩ := exists_lp_hoffman A
  have hne : S.Nonempty := by rw [hS]; exact ⟨0, Set.mem_Ici.mpr le_rfl⟩
  have hw (y : Plane) : ∃ p ∈ S, ‖y - p‖ ≤ H * ‖(-y)⁺‖ := by
    simpa [A] using h 0 hne y
  refine ⟨hS, hx, hr, H, ?_, hw⟩
  obtain ⟨p, hp, hle⟩ := hw x
  have hp₀ : 0 ≤ p 0 := (mem_lpFeasible_iff.mp hp).2 0
  have hd : 3 ≤ ‖x - p‖ := by
    rw [← sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 3) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (3 : ℝ) ^ 2 ≤ (-3 - p 0) ^ 2 + (4 - p 1) ^ 2
    nlinarith only [hp₀, sq_nonneg (p 0), sq_nonneg (4 - p 1)]
  rw [hr] at hle
  linarith

/-- On the simplex segment the unique minimizer is `(0,1)`. The gap of `(1,0)` is one,
so every Hoffman bound from the cost row must pay at least `√2`. -/
theorem simplex_lp_gap :
    let A := innerSL ℝ (!₂[1, 1] : Plane)
    let c : Plane := !₂[1, 0]
    let S := lpFeasible A 1
    let M := minimizers (fun x => ⟪c, x⟫) S
    optimalValue (fun x => ⟪c, x⟫) S = 0 ∧ M = {(!₂[0, 1] : Plane)} ∧
      c ∈ S ∧ ⟪c, c⟫ = 1 ∧ Metric.infDist c M = Real.sqrt 2 ∧
      ∃ H : ℝ, Real.sqrt 2 ≤ H ∧ ∀ x ∈ S, Metric.infDist x M ≤ H * ⟪c, x⟫ := by
  intro A c S M
  let p : Plane := !₂[0, 1]
  have hS (x : Plane) : x ∈ S ↔ x 0 + x 1 = 1 ∧ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
    rw [mem_lpFeasible_iff]
    change A x = 1 ∧ (∀ i, 0 ≤ x i) ↔ _
    simp [A, PiLp.inner_apply, Fin.sum_univ_two, Fin.forall_fin_two]
  have hc (x : Plane) : ⟪c, x⟫ = x 0 := by
    simp [c, PiLp.inner_apply, Fin.sum_univ_two]
  have hcp : ⟪c, p⟫ = 0 := by simp [hc, p]
  have hp : p ∈ M := by
    refine ⟨(hS p).mpr (by norm_num [p]), fun x hx => ?_⟩
    exact hcp.le.trans (((hS x).mp hx).2.1.trans (hc x).ge)
  have hval := (mem_minimizers_iff_optimalValue.mp hp).2.trans (congrArg Real.toEReal hcp)
  have hM : M = {p} := by
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, by rintro rfl; exact hp⟩
    have hx₀ : x 0 = 0 := (hc x).symm.trans ((eq_of_mem_minimizers hx hp).trans hcp)
    have hx₁ := ((hS x).mp hx.1).1
    simp only [hx₀, zero_add] at hx₁
    simp [PiLp.ext_iff, Fin.forall_fin_two, p, hx₀, hx₁]
  have hcs : c ∈ S := (hS c).mpr (by norm_num [c])
  have hcc : ⟪c, c⟫ = 1 := (hc c).trans rfl
  have hd : Metric.infDist c M = Real.sqrt 2 := by
    rw [hM, Metric.infDist_singleton, dist_eq_norm,
      ← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
      EuclideanSpace.real_norm_sq_eq]
    norm_num [c, p, Fin.sum_univ_two]
  obtain ⟨H, _, h⟩ := exists_lp_infDist_le_gap A c
  have hbound (x) (hx : x ∈ S) : Metric.infDist x M ≤ H * ⟪c, x⟫ := by
    simpa only [sub_zero] using h 1 0 hval x hx
  refine ⟨hval.trans EReal.coe_zero, hM, hcs, hcc, hd, H, ?_, hbound⟩
  simpa only [hcc, hd, mul_one] using hbound c hcs

/-- Packing both kinds of QP rows: `-x ≤ 0`, `2x = 4`. The two violations at `-1`
are `1` and `6`, while the only possible repair is `2`. -/
theorem packed_qp :
    let a := fun _ : Unit => (-1 : ℝ)
    let d := fun _ : Unit => (2 : ℝ)
    let e := fun _ : Unit => (4 : ℝ)
    let S := qpFeasible a 0 d e
    let R := Mixed.violation (Mixed.innerRows a) 0 (Mixed.innerRows d) (WithLp.toLp 2 e)
    S = {2} ∧ R (-1) = 7 ∧ ∃ H : ℝ, 0 < H ∧ 3 ≤ H * 7 ∧ ∀ x, ‖x - 2‖ ≤ H * R x := by
  intro a d e S R
  have hS : S = {2} := by
    ext x
    simp [S, mem_qpFeasible_iff, a, d, e]
    constructor
    · rintro ⟨_, h⟩
      linarith
    · rintro rfl
      norm_num
  have hr : R (-1) = 7 := by
    unfold R Mixed.violation
    have hi : ‖((Mixed.innerRows a) (-1) - 0)⁺‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Mixed.norm_posPart_sq]
      norm_num [Mixed.innerRows_apply, Real.inner_apply, a]
    have he : ‖Mixed.innerRows d (-1) - WithLp.toLp 2 e‖ = 6 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 6), EuclideanSpace.real_norm_sq_eq]
      norm_num [Mixed.innerRows_apply, Real.inner_apply, d, e]
    rw [hi, he]
    norm_num
  obtain ⟨H, hH, h⟩ := exists_qp_hoffman a d
  have hne : S.Nonempty := by rw [hS]; exact Set.singleton_nonempty _
  have hbound (x : ℝ) : ‖x - 2‖ ≤ H * R x := by
    obtain ⟨p, hp, hle⟩ := h 0 e hne x
    have he : p = 2 := Set.mem_singleton_iff.mp (hS ▸ (show p ∈ S from hp))
    subst p
    exact hle
  refine ⟨hS, hr, H, hH, ?_, hbound⟩
  have hb := hbound (-1)
  norm_num [hr, Real.norm_eq_abs] at hb
  exact hb

/-- The LP gap estimate fails on the half-line for the convex quadratic `x²`:
for any proposed constant, a sufficiently small positive point violates it. -/
theorem quadratic_gap_failure :
    let Q := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let f := quadraticObjective Q 0
    let S := qpFeasible (fun _ : Unit => (-1 : ℝ)) 0 (0 : Empty → ℝ) 0
    (∀ x, f x = x ^ 2) ∧ S = Set.Ici 0 ∧ optimalValue f S = 0 ∧ minimizers f S = {0} ∧
      ¬ ∃ H : ℝ, ∀ x ∈ S, Metric.infDist x (minimizers f S) ≤ H * (f x - 0) := by
  intro Q f S
  have hf (x : ℝ) : f x = x ^ 2 := by
    change 1 / 2 * ⟪(2 : ℝ) • x, x⟫ - ⟪(0 : ℝ), x⟫ = x ^ 2
    rw [Real.inner_apply, Real.inner_apply, smul_eq_mul]
    ring
  have hS : S = Set.Ici 0 := by ext x; simp [S, mem_qpFeasible_iff]
  have h₀ : 0 ∈ minimizers f S := by
    refine ⟨by simp [hS], fun x _ => ?_⟩
    simpa [hf] using sq_nonneg x
  have hm : minimizers f S = {0} := by
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨fun hx => ?_, by rintro rfl; exact h₀⟩
    simpa [hf, sq_eq_zero_iff] using eq_of_mem_minimizers hx h₀
  refine ⟨hf, hS, by simpa [hf] using (mem_minimizers_iff_optimalValue.mp h₀).2, hm, ?_⟩
  rintro ⟨H, h⟩
  let x := 1 / (|H| + 1)
  have hx : 0 < x := by unfold x; positivity
  have hl : H * x < 1 := by
    unfold x
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith [le_abs_self H]
  have hb := h x (by rw [hS]; exact hx.le)
  rw [hm, Metric.infDist_singleton, Real.dist_eq, sub_zero, abs_of_pos hx, hf, sub_zero] at hb
  nlinarith only [hb, mul_lt_mul_of_pos_right hl hx]

end Optimlib.Examples.ExactPenalty

#print axioms Optimlib.Mixed.innerRows
#print axioms Optimlib.Mixed.innerRows_apply
#print axioms Optimlib.qpFeasible_eq_polyhedron
#print axioms Optimlib.exists_qp_hoffman
#print axioms Optimlib.lpFeasible_eq_polyhedron
#print axioms Optimlib.lpFeasible_comp_isometry
#print axioms Optimlib.exists_lp_hoffman
#print axioms Optimlib.lpCostRows
#print axioms Optimlib.lpCostBound
#print axioms Optimlib.lp_minimizers_eq_polyhedron
#print axioms Optimlib.violation_lpCostRows
#print axioms Optimlib.exists_lp_gap_bound
#print axioms Optimlib.exists_lp_infDist_le_gap
#print axioms Optimlib.Mixed.penaltyObjective
#print axioms Optimlib.Mixed.penaltyObjective_of_mem
#print axioms Optimlib.Mixed.exists_penalty_repair
#print axioms Optimlib.Mixed.exists_feasible_le_penalty
#print axioms Optimlib.Mixed.optimalValue_penalty
#print axioms Optimlib.Mixed.minimizers_penalty
#print axioms Optimlib.Mixed.exists_feasible_of_penalty_le
#print axioms Optimlib.Mixed.exists_exactPenalty
#print axioms Optimlib.Examples.ExactPenalty.halfLine_violation
#print axioms Optimlib.Examples.ExactPenalty.halfLine_feasible
#print axioms Optimlib.Examples.ExactPenalty.halfLine_hoffman
#print axioms Optimlib.Examples.ExactPenalty.halfLine_constrained
#print axioms Optimlib.Examples.ExactPenalty.above_threshold
#print axioms Optimlib.Examples.ExactPenalty.at_threshold
#print axioms Optimlib.Examples.ExactPenalty.below_threshold
#print axioms Optimlib.Examples.ExactPenalty.repair_tolerance
#print axioms Optimlib.Examples.ExactPenalty.unattained_infimum
#print axioms Optimlib.Examples.ExactPenalty.lp_orthant_repair
#print axioms Optimlib.Examples.ExactPenalty.simplex_lp_gap
#print axioms Optimlib.Examples.ExactPenalty.packed_qp
#print axioms Optimlib.Examples.ExactPenalty.quadratic_gap_failure
