/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Finite affine maxima, conjugate certificates and the graph of `∂|·|`

A bounded domain tests the height-independent rows. Absolute value tests the two
opposite slopes, their common active point and the failure of graph convexity.
-/

set_option autoImplicit false

open Set

namespace Optimlib.Examples.PolyhedralFunction

local notation "absE" => (fun x : ℝ => Real.toEReal |x|)
local notation "interval" => Icc (-1 : ℝ) 1
local notation "Plane" => WithLp 2 (ℝ × ℝ)

/-- Absolute value is finite at every point, in particular at zero. -/
theorem abs_proper : IsProperFunction absE :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

/-- Construct an epigraph from two different affine intercepts on a proper subdomain. -/
theorem restricted_max :
    let f := fun x : ℝ => if x ∈ interval then (↑(max (x + 1) (-x + 2)) : EReal) else ⊤
    IsProperFunction f ∧ IsPolyhedralFunction f ∧ effectiveDomain f = interval ∧
      f 0 = ↑(2 : ℝ) ∧ f 2 = ⊤ := by
  intro f
  have dom : effectiveDomain f = interval := by
    ext x
    by_cases hx : x ∈ interval <;> simp [mem_effectiveDomain, f, hx, -mem_Icc]
  have hf : IsProperFunction f := by
    refine ⟨fun x => ?_, 0, by rw [dom]; norm_num⟩
    by_cases hx : x ∈ interval <;> simp [f, hx, -mem_Icc]
  refine ⟨hf, (isPolyhedralFunction_iff_affine_max hf).mpr ?_, dom,
    by norm_num [f], by norm_num [f]⟩
  let I := ContinuousLinearMap.id ℝ ℝ
  let a := fun i : Bool => if i then -I else I
  let b := fun i : Bool => if i then (2 : ℝ) else 1
  have hC := isPolyhedralFunction_convexIndicator_iff.mp
    isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  refine ⟨interval, ⟨0, by norm_num⟩, hC, Bool, inferInstance, inferInstance, a, b, ?_, ?_⟩
  · intro x hx
    rw [show f x = ↑(max (x + 1) (-x + 2)) from ite_eq_left hx, EReal.coe_eq_coe_iff]
    apply eq_of_forall_ge_iff
    intro t
    rw [max_le_iff, ciSup_le_iff (Finite.bddAbove_range _), Bool.forall_bool]
    rfl
  · exact fun _ hx => ite_eq_right hx

/-- Extract both slopes from a finite representation. At an active point `x`,
the bounds at `0` and `2x` force the intercept of the active row to vanish. -/
theorem abs_opposite_rows :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ℝ →L[ℝ] ℝ) (b : ι → ℝ),
      (∀ x : ℝ, |x| = ⨆ i, a i x + b i) ∧
      ∃ i j, i ≠ j ∧ a i 1 = 1 ∧ b i = 0 ∧ a j 1 = -1 ∧ b j = 0 := by
  obtain ⟨C, _, _, ι, hι, hn, a, b, h, hout⟩ :=
    (isPolyhedralFunction_iff_affine_max abs_proper).mp isPolyhedralFunction_abs
  have repr (x : ℝ) : |x| = ⨆ i, a i x + b i := by
    have hx : x ∈ C := Classical.byContradiction fun hx => EReal.coe_ne_top _ (hout x hx)
    exact EReal.coe_eq_coe_iff.mp (h x hx)
  have bound (x : ℝ) (i : ι) : a i x + b i ≤ |x| := by
    rw [repr x]
    exact le_ciSup (Finite.bddAbove_range (fun i => a i x + b i)) i
  have active (x : ℝ) : ∃ i, a i x = |x| ∧ b i = 0 := by
    obtain ⟨i, hi⟩ := Finite.ciSup_mem (fun i => a i x + b i)
    rw [← repr x] at hi
    have hzero := bound 0 i
    have htwo := bound (x + x) i
    rw [map_zero, abs_zero] at hzero
    rw [map_add, show |x + x| = 2 * |x| by rw [← two_mul, abs_mul, abs_of_pos zero_lt_two]] at htwo
    exact ⟨i, by linarith, by linarith⟩
  obtain ⟨i, hi, hbi⟩ := active 1
  obtain ⟨j, hj, hbj⟩ := active (-1)
  rw [abs_one] at hi
  rw [map_neg, abs_neg, abs_one] at hj
  exact ⟨ι, hι, hn, a, b, repr, i, j, by rintro rfl; linarith, hi, hbi, by linarith, hbj⟩

/-- Without a lower epigraph row the value may be `⊥`, not a finite maximum. -/
theorem no_lower_row :
    let f : ℝ → EReal := fun _ => ⊥
    IsPolyhedralFunction f ∧ ¬ IsProperFunction f ∧
      ¬ ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → ℝ →L[ℝ] ℝ) (b : ι → ℝ),
        f 0 = ↑(⨆ i, a i 0 + b i) := by
  intro f
  refine ⟨?_, fun h => h.ne_bot 0 rfl, ?_⟩
  · unfold IsPolyhedralFunction
    convert IsPolyhedralSet.halfSpace (0 : ℝ × ℝ →L[ℝ] ℝ) 0 using 1
    ext p
    simp [f, mem_realEpigraph]
  · rintro ⟨ι, _, _, a, b, h⟩
    exact EReal.coe_ne_bot _ h.symm

/-- An inconsistent domain also gives a polyhedral epigraph but no proper function. -/
theorem empty_domain :
    let f := convexIndicator (∅ : Set ℝ)
    IsPolyhedralFunction f ∧ effectiveDomain f = ∅ ∧ ¬ IsProperFunction f := by
  intro f
  refine ⟨isPolyhedralFunction_convexIndicator_iff.mpr ?_, by simp [f], by simp [f]⟩
  convert IsPolyhedralSet.halfSpace (0 : ℝ →L[ℝ] ℝ) (-1) using 1
  ext
  norm_num

/-- Conjugation in both directions, including the endpoints and an exterior slope. -/
theorem abs_conjugate_pair :
    fenchelConjugate absE = convexIndicator interval ∧
    fenchelConjugate (convexIndicator interval) = absE ∧
    IsPolyhedralFunction (fenchelConjugate absE) ∧
    IsPolyhedralFunction (fenchelConjugate (convexIndicator interval)) ∧
    fenchelConjugate absE (-1) = 0 ∧ fenchelConjugate absE 1 = 0 ∧
      fenchelConjugate absE 2 = ⊤ := by
  have h := isProperFunction_convexIndicator_iff.mpr (show Set.Nonempty interval from ⟨0, by norm_num⟩)
  refine ⟨fenchelConjugate_abs, fenchelConjugate_convexIndicator_Icc_neg_one_one,
    isPolyhedralFunction_abs.fenchelConjugate abs_proper,
    isPolyhedralFunction_convexIndicator_Icc_neg_one_one.fenchelConjugate h, ?_⟩
  norm_num [fenchelConjugate_abs, convexIndicator]

/-- A multiplier certifies slope one with zero cost. No multiplier certifies
slope two, even if the cost is unrestricted. -/
theorem abs_multipliers :
    ∃ (ι : Type) (_ : Fintype ι) (B : Plane →L[ℝ] EuclideanSpace ℝ ι) (d : EuclideanSpace ℝ ι),
      (∀ p : Plane, p.ofLp ∈ realEpigraph absE ↔ B p ≤ d) ∧
      (∃ μ, 0 ≤ μ ∧ B.adjoint μ = WithLp.toLp 2 (1, -1) ∧ inner ℝ μ d = 0) ∧
      ¬ ∃ μ, 0 ≤ μ ∧ B.adjoint μ = WithLp.toLp 2 (2, -1) := by
  obtain ⟨ι, hι, B, d, rows, dual⟩ := isPolyhedralFunction_abs.exists_epigraph_farkas abs_proper
  refine ⟨ι, hι, B, d, rows, ?_, ?_⟩
  · obtain ⟨μ, hμ, ha, hd⟩ := (dual 1 0).mp (by norm_num [fenchelConjugate_abs, convexIndicator])
    have hlo := (dual 1 (inner ℝ μ d)).mpr ⟨μ, hμ, ha, le_rfl⟩
    norm_num [fenchelConjugate_abs, convexIndicator] at hlo
    exact ⟨μ, hμ, ha, le_antisymm hd hlo⟩
  · rintro ⟨μ, hμ, ha⟩
    have h := (dual 2 (inner ℝ μ d)).mpr ⟨μ, hμ, ha, le_rfl⟩
    norm_num [fenchelConjugate_abs, convexIndicator] at h

/-- The slopes at zero fill the interval between the two one-sided slopes. -/
theorem abs_subdiff_cases (x u : ℝ) :
    u ∈ convexSubdiff absE x ↔
      (x ≤ 0 ∧ u = -1) ∨ (x = 0 ∧ u ∈ interval) ∨ (0 ≤ x ∧ u = 1) := by
  rw [← fenchelYoung_eq_iff abs_proper, fenchelConjugate_abs, Real.inner_apply]
  by_cases hu : u ∈ interval
  · rw [convexIndicator_of_mem hu, add_zero, EReal.coe_eq_coe_iff]
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp only [abs_of_neg hx, hx.le, hx.ne, hx.not_ge, true_and, false_and, or_false]
      exact ⟨fun h => mul_right_cancel₀ hx.ne (by simpa using h), by rintro rfl; simp⟩
    · simp [hu, -mem_Icc]
    · simp only [abs_of_pos hx, hx.le, hx.ne', hx.not_ge, true_and, false_and, false_or]
      exact ⟨fun h => mul_right_cancel₀ hx.ne' (by simpa using h), by rintro rfl; simp⟩
  · have hl : u ≠ -1 := by rintro rfl; norm_num at hu
    have hr : u ≠ 1 := by rintro rfl; norm_num at hu
    simp [hu, hl, hr, -mem_Icc, -EReal.coe_mul]

/-- All three pieces are closed polyhedra; neighboring pieces share an endpoint. -/
theorem abs_graph_three_pieces :
    let left := {p : Plane | p.fst ≤ 0 ∧ p.snd = -1}
    let middle := {p : Plane | p.fst = 0 ∧ p.snd ∈ interval}
    let right := {p : Plane | 0 ≤ p.fst ∧ p.snd = 1}
    IsPolyhedralSet left ∧ IsPolyhedralSet middle ∧ IsPolyhedralSet right ∧
      setValuedGraph (convexSubdiff absE) = left ∪ (middle ∪ right) := by
  intro left middle right
  let X := WithLp.fstL 2 ℝ ℝ ℝ
  let U := WithLp.sndL 2 ℝ ℝ ℝ
  have hC := isPolyhedralFunction_convexIndicator_iff.mp
    isPolyhedralFunction_convexIndicator_Icc_neg_one_one
  refine ⟨(IsPolyhedralSet.halfSpace X 0).inter (IsPolyhedralSet.eq U (-1)),
    (IsPolyhedralSet.eq X 0).inter (hC.preimage U), ?_, Set.ext fun p => abs_subdiff_cases p.fst p.snd⟩
  convert (IsPolyhedralSet.halfSpace (-X) 0).inter (IsPolyhedralSet.eq U 1) using 1
  ext p
  exact and_congr neg_nonpos.symm Iff.rfl

/-- The graph contains `(0,0)` and `(2,1)`, but excludes their midpoint `(1,1/2)`. -/
theorem abs_graph_midpoint :
    let G := setValuedGraph (convexSubdiff absE)
    let p : Plane := WithLp.toLp 2 (0, 0)
    let q : Plane := WithLp.toLp 2 (2, 1)
    p ∈ G ∧ q ∈ G ∧ midpoint ℝ p q = WithLp.toLp 2 (1, 1 / 2) ∧ midpoint ℝ p q ∉ G := by
  intro G p q
  have hm : midpoint ℝ p q = WithLp.toLp 2 (1, 1 / 2) := by
    unfold p q
    rw [midpoint_eq_smul_add, ← WithLp.toLp_add, ← WithLp.toLp_smul, Prod.mk_add_mk, Prod.smul_mk]
    norm_num
  rw [hm]
  norm_num [p, q, G, abs_subdiff_cases]

/-- The union theorem cannot be strengthened to polyhedrality of the whole graph. -/
theorem abs_graph_not_polyhedral :
    let G := setValuedGraph (convexSubdiff absE)
    IsFiniteUnionOfPolyhedra G ∧ ¬ Convex ℝ G ∧ ¬ IsPolyhedralSet G := by
  intro G
  obtain ⟨hp, hq, _, hm⟩ := abs_graph_midpoint
  have hn : ¬ Convex ℝ G := fun hc => hm (hc.midpoint_mem hp hq)
  exact ⟨isPolyhedralFunction_abs.convexSubdiff_graph abs_proper, hn, fun h => hn h.convex⟩

end Optimlib.Examples.PolyhedralFunction

#print axioms Optimlib.IsPolyhedralFunction
#print axioms Optimlib.IsPolyhedralFunction.effectiveDomain
#print axioms Optimlib.isPolyhedralFunction_convexIndicator_iff
#print axioms Optimlib.isPolyhedralFunction_iff_affine_max
#print axioms Optimlib.IsPolyhedralFunction.exists_epigraph_farkas
#print axioms Optimlib.IsPolyhedralFunction.fenchelConjugate
#print axioms Optimlib.isPolyhedralFunction_convexIndicator_Icc_neg_one_one
#print axioms Optimlib.fenchelConjugate_convexIndicator_Icc_neg_one_one
#print axioms Optimlib.isPolyhedralFunction_abs
#print axioms Optimlib.fenchelConjugate_abs
#print axioms Optimlib.IsFiniteUnionOfPolyhedra
#print axioms Optimlib.IsPolyhedralFunction.convexSubdiff_graph
#print axioms Optimlib.Examples.PolyhedralFunction.abs_proper
#print axioms Optimlib.Examples.PolyhedralFunction.restricted_max
#print axioms Optimlib.Examples.PolyhedralFunction.abs_opposite_rows
#print axioms Optimlib.Examples.PolyhedralFunction.no_lower_row
#print axioms Optimlib.Examples.PolyhedralFunction.empty_domain
#print axioms Optimlib.Examples.PolyhedralFunction.abs_conjugate_pair
#print axioms Optimlib.Examples.PolyhedralFunction.abs_multipliers
#print axioms Optimlib.Examples.PolyhedralFunction.abs_subdiff_cases
#print axioms Optimlib.Examples.PolyhedralFunction.abs_graph_three_pieces
#print axioms Optimlib.Examples.PolyhedralFunction.abs_graph_midpoint
#print axioms Optimlib.Examples.PolyhedralFunction.abs_graph_not_polyhedral
