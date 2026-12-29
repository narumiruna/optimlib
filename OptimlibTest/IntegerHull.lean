/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Linear minima and exact integer relaxations

A face with a line need not have a vertex. On the unit interval the LP and IP
values agree, but a fractional point can minimize too. Omitting a single integer
candidate can break the equality for a finite list.
-/

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.IntegerHull

open Matrix IntegerPolyhedron

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Line" => EuclideanSpace ℝ (Fin 1)
local notation "Scalar" => Matrix (Fin 1) (Fin 1) ℤ

/-- Minimizing height on a half-plane gives an entire optimal line. The finite
point representation from Minkowski–Weyl contains a generator on that line. -/
theorem halfplane_optimal_line :
    let c : Plane := !₂[0, 1]
    let S := {x : Plane | 1 ≤ ⟪c, x⟫}
    BddBelow ((fun x => ⟪c, x⟫) '' S) ∧
      (∀ t : ℝ, !₂[t, 1] ∈ minimizers (fun x => ⟪c, x⟫) S ∧ ⟪c, !₂[t, 1]⟫ = 1) ∧
      ∃ V : Set Plane, V.Finite ∧ S = convexHull ℝ V + recessionCone S ∧
        ∃ v ∈ V, v ∈ minimizers (fun x => ⟪c, x⟫) S := by
  intro c S
  have hS : IsPolyhedralSet S := by
    convert IsPolyhedralSet.halfSpace (-(innerSL ℝ c)) (-1) using 1
    ext x
    change 1 ≤ ⟪c, x⟫ ↔ -⟪c, x⟫ ≤ -1
    rw [neg_le_neg_iff]
  have hc (t : ℝ) : ⟪c, !₂[t, 1]⟫ = 1 := by
    simp [c, PiLp.inner_apply, Fin.sum_univ_two]
  have hne : S.Nonempty := ⟨!₂[0, 1], (hc 0).ge⟩
  have hd : ∀ d ∈ recessionCone S, 0 ≤ ⟪c, d⟫ := by
    intro d hd
    have h : 1 ≤ ⟪c, !₂[0, 1] + (1 : ℝ) • d⟫ := hd _ (hc 0).ge 1 zero_le_one
    rwa [one_smul, inner_add_right, hc, le_add_iff_nonneg_right] at h
  obtain ⟨V, hV, he⟩ := hS.exists_finite_convexHull_add_recessionCone hne
  exact ⟨(hS.bddBelow_inner_iff hne c).mpr hd,
    fun t => ⟨⟨(hc t).ge, fun _ hy => (hc t).le.trans hy⟩, hc t⟩,
    V, hV, he, exists_minimizer_mem_of_finite_generators hne hV he hd⟩

/-- With no constraint rows, the unit ray makes both values `⊥` for cost `-x`. -/
theorem negative_cost_ray :
    let A : Matrix (Fin 0) (Fin 1) ℤ := 0
    let S := P A 0
    let c : Line := !₂[-1]
    ¬ BddBelow ((fun x => ⟪c, x⟫) '' S) ∧ optimalValue (fun x => ⟪c, x⟫) S = ⊥ ∧
      optimalValue (fun z => ⟪c, ι z⟫) (Z S) = ⊥ := by
  intro A S c
  have hne : S.Nonempty := ⟨0, le_rfl, fun i => Fin.elim0 i⟩
  have hd : (!₂[1] : Line) ∈ recessionCone S := by
    intro x hx t ht
    refine ⟨?_, fun i => Fin.elim0 i⟩
    intro i
    fin_cases i
    change 0 ≤ x 0 + t * 1
    exact add_nonneg (hx.1 0) (by simpa using ht)
  have hneg : ⟪c, !₂[1]⟫ < 0 := by norm_num [c, PiLp.inner_apply, Real.inner_apply]
  have hb := optimalValue_eq_bot_of_recessionCone_neg hne hd hneg
  exact ⟨fun h => hneg.not_ge (((isPolyhedralSet_P A 0).bddBelow_inner_iff hne c).mp h _ hd),
    hb, (optimalValue_eq_integer_of_tu (emptyRows_isTotallyUnimodular A) 0 c).symm.trans hb⟩

/-- Append the identity to the empty system, then select its only row. -/
theorem identity_tu : (1 : Scalar).IsTotallyUnimodular :=
  (emptyRows_isTotallyUnimodular (0 : Matrix (Fin 0) (Fin 1) ℤ)).fromRows_one.submatrix
    Sum.inr id

/-- On the inconsistent interval `0 ≤ x ≤ -1`, both infima are `⊤`. The empty
cost set is bounded below despite the negative-cost recession direction. -/
theorem infeasible_interval :
    let S := P (1 : Scalar) ![-1]
    let c : Line := !₂[-1]
    optimalValue (fun x => ⟪c, x⟫) S = ⊤ ∧ optimalValue (fun z => ⟪c, ι z⟫) (Z S) = ⊤ ∧
      BddBelow ((fun x => ⟪c, x⟫) '' S) ∧ ∃ d ∈ recessionCone S, ⟪c, d⟫ < 0 := by
  intro S c
  have he : S = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro x hx
    have h₀ : 0 ≤ x 0 := hx.1 0
    have h₁ := hx.2 0
    norm_num [integerPoint, mulVec, dotProduct] at h₁
    linarith
  have hv : optimalValue (fun x => ⟪c, x⟫) S = ⊤ := by rw [he, optimalValue_empty]
  refine ⟨hv, (optimalValue_eq_integer_of_tu identity_tu _ c).symm.trans hv, ?_, !₂[1], ?_, ?_⟩
  · rw [he, Set.image_empty]; exact bddBelow_empty
  · rw [he]; exact fun _ hx => hx.elim
  · norm_num [c, PiLp.inner_apply, Real.inner_apply]

/-- The scalar identity with right-hand side one defines the unit interval. -/
theorem mem_unit_interval (x : Line) :
    x ∈ P (1 : Scalar) ![1] ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 := by
  change ((∀ i, 0 ≤ x i) ∧ (1 : Scalar).map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint ![1]) ↔ _
  norm_num [Fin.forall_fin_one, Pi.le_def, integerPoint, mulVec, dotProduct]

/-- Zero cost on `[0,1]` admits an integer optimum and also the noninteger optimum `1/2`. -/
theorem fractional_optimum :
    let S := P (1 : Scalar) ![1]
    let c := (0 : Line)
    let x : Line := !₂[1 / 2]
    (∃ z ∈ Z S, ι z ∈ minimizers (fun y => ⟪c, y⟫) S) ∧
      x ∈ minimizers (fun y => ⟪c, y⟫) S ∧ x ∉ Set.range ι := by
  intro S c x
  have hx : x ∈ S := (mem_unit_interval x).mpr (by norm_num [x])
  have hb : BddBelow ((fun y => ⟪c, y⟫) '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, _, rfl⟩
    simp [c]
  refine ⟨exists_integer_minimizer_of_tu identity_tu ⟨x, hx⟩ hb, ⟨hx, ?_⟩, ?_⟩
  · rw [isMinOn_iff]; simp [c]
  · rintro ⟨z, hz⟩
    have h : (z 0 : ℝ) = 1 / 2 := congrArg (fun y : Line => y 0) hz
    have hh : 2 * z 0 = 1 := by exact_mod_cast (show (2 : ℝ) * z 0 = 1 by linarith)
    omega

/-- A positive slack is free in the objective. A positive multiplier fails even
when it obeys the adjoint bound from the original column. -/
theorem slack_and_dual_sign :
    let A := ContinuousLinearMap.id ℝ Line
    let b : Line := !₂[1]
    let w := LPSlack.lift A b !₂[1 / 2]
    w ∈ lpFeasible (LPSlack.op A) b ∧ w (.inr 0) = 1 / 2 ∧ ⟪LPSlack.cost b, w⟫ = 1 / 2 ∧
      A.adjoint b ≤ b ∧ b ∉ lpDualFeasible (LPSlack.op A) (LPSlack.cost b) := by
  intro A b w
  refine ⟨LPSlack.lift_mem_lpFeasible_iff.mpr ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> intro i <;> fin_cases i <;> norm_num [A, b]
  · change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  · rw [LPSlack.inner_cost]
    change ⟪b, !₂[1 / 2]⟫ = 1 / 2
    norm_num [b, PiLp.inner_apply, Real.inner_apply]
  · rw [show A = ContinuousLinearMap.id ℝ Line from rfl, ContinuousLinearMap.adjoint_id]
    exact le_rfl
  · rw [LPSlack.lpDualFeasible_eq]
    exact fun h => one_pos.not_ge (h.2 0)

/-- Minimizing `-x` on `[0,1]` gives a common optimizer at value `-1` and a
negative optimal multiplier with exactly that value. -/
theorem common_optimum_and_dual :
    let S := P (1 : Scalar) ![1]
    let c : Line := !₂[-1]
    ∃ z ∈ minimizers (fun w => ⟪c, ι w⟫) (Z S),
      ι z ∈ minimizers (fun x => ⟪c, x⟫) S ∧ ⟪c, ι z⟫ = -1 ∧
      ∃ y ∈ minimizers (fun y => -⟪ι ![1], y⟫) {y : Line | y ≤ c ∧ y ≤ 0},
        y 0 = -1 ∧ ⟪c, ι z⟫ = ⟪ι ![1], y⟫ := by
  intro S c
  have hc (x : Line) : ⟪c, x⟫ = -x 0 := by simp [c, PiLp.inner_apply]
  have hm : (!₂[1] : Line) ∈ minimizers (fun x => ⟪c, x⟫) S := by
    refine ⟨(mem_unit_interval _).mpr ⟨zero_le_one, le_rfl⟩, fun x hx => ?_⟩
    change ⟪c, !₂[1]⟫ ≤ ⟪c, x⟫
    rw [hc, hc, neg_le_neg_iff]
    exact ((mem_unit_interval x).mp hx).2
  have hp : optimalValue (fun x => ⟪c, x⟫) S = ((-1 : ℝ) : EReal) := by
    rw [(mem_minimizers_iff_optimalValue.mp hm).2, hc]
    rfl
  obtain ⟨z, hz, hzm, hzv⟩ := exists_integer_minimizer_of_integral_of_finite
    (integral_of_tu identity_tu ![1]) (isPolyhedralSet_P _ _) hp
  have hne : S.Nonempty := ⟨_, hm.1⟩
  have hb : BddBelow ((fun x => ⟪c, x⟫) '' S) := by
    refine ⟨⟪c, !₂[1]⟫, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hm.2 hx
  obtain ⟨x, hx, y, hy, he⟩ := strong_duality_of_recessionCone hne
    (inner_nonneg_on_recessionCone_of_bddBelow hne hb)
  simp only [Matrix.map_one _ (map_zero _) (map_one _), transpose_one, one_mulVec] at hy
  have hgap := (eq_of_mem_minimizers hzm hx).trans he
  refine ⟨z, hz, hzm, hzv, y, hy, ?_, hgap⟩
  simpa [PiLp.inner_apply, Real.inner_apply] using hgap.symm.trans hzv

/-- The same unit interval in ordinary coordinates for `IsIntegerRelaxation`. -/
def box : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

/-- Switching to Euclidean coordinates leaves the interval unchanged. -/
theorem image_box : WithLp.toLp 2 '' box = P (1 : Scalar) ![1] := by
  ext x
  rw [mem_unit_interval]
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hu
  · exact fun hx => ⟨x.ofLp, hx, rfl⟩

/-- Enumerating both endpoints gives exactness for every linear cost. -/
theorem exhaustive_list (c : Line) :
    let T : Finset (Fin 1 → ℤ) := {0, 1}
    IsIntegerRelaxation T box ∧
      optimalValue (fun x => ⟪c, WithLp.toLp 2 x⟫) box = optimalValue (fun z => ⟪c, ι z⟫) T := by
  intro T
  have ht : IsIntegerRelaxation T box := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num [box, integerPoint]
  refine ⟨ht, ht.optimalValue_eq_integer ?_ ?_ c⟩
  · rw [image_box]; exact integral_of_tu identity_tu _
  · intro z hz
    rw [image_box, mem_Z_iff, mem_unit_interval, ι_apply] at hz
    have h : 0 ≤ z 0 ∧ z 0 ≤ 1 := by exact_mod_cast hz
    simp only [T, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
      funext_iff, Fin.forall_fin_one, Pi.zero_apply, Pi.one_apply]
    omega

/-- Keeping only zero still gives a relaxation, but its integer list misses the
best endpoint for cost `-x`, so integrality of the box alone does not suffice. -/
theorem incomplete_list_gap :
    let T : Finset (Fin 1 → ℤ) := {0}
    let c : Line := !₂[-1]
    IsIntegerRelaxation T box ∧ Integral (WithLp.toLp 2 '' box) ∧
      optimalValue (fun x => ⟪c, WithLp.toLp 2 x⟫) box < optimalValue (fun z => ⟪c, ι z⟫) T := by
  intro T c
  have hm : 0 ∈ minimizers (fun z => ⟪c, ι z⟫) T := by
    simp [T, mem_minimizers_iff, isMinOn_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hz' : z = 0 := by simpa [T] using hz
    subst z; norm_num [box, integerPoint]
  · rw [image_box]; exact integral_of_tu identity_tu _
  · rw [(mem_minimizers_iff_optimalValue.mp hm).2]
    refine (optimalValue_le _ (show (1 : Fin 1 → ℝ) ∈ box from ⟨zero_le_one, le_rfl⟩)).trans_lt ?_
    rw [EReal.coe_lt_coe_iff]
    norm_num [c, PiLp.inner_apply, Real.inner_apply]

end Optimlib.Examples.IntegerHull

#print axioms Optimlib.optimalValue_eq_bot_of_recessionCone_neg
#print axioms Optimlib.inner_nonneg_on_recessionCone_of_bddBelow
#print axioms Optimlib.exists_minimizer_mem_of_finite_generators
#print axioms Optimlib.IsPolyhedralSet.minimizers_inner_nonempty
#print axioms Optimlib.IsPolyhedralSet.bddBelow_inner_iff
#print axioms Optimlib.IntegerPolyhedron.Integral.exists_integer_le
#print axioms Optimlib.optimalValue_eq_integer_of_integral
#print axioms Optimlib.exists_integer_minimizer_of_integral
#print axioms Optimlib.exists_integer_minimizer_of_integral_of_isCompact
#print axioms Optimlib.exists_integer_minimizer_of_integral_of_finite
#print axioms Optimlib.IsIntegerRelaxation.optimalValue_eq_integer
#print axioms Optimlib.optimalValue_eq_integer_of_tu
#print axioms Optimlib.exists_integer_minimizer_of_tu
#print axioms Optimlib.LPSlack.op
#print axioms Optimlib.LPSlack.lift
#print axioms Optimlib.LPSlack.proj
#print axioms Optimlib.LPSlack.cost
#print axioms Optimlib.LPSlack.proj_lift
#print axioms Optimlib.LPSlack.lift_proj
#print axioms Optimlib.LPSlack.lift_mem_lpFeasible_iff
#print axioms Optimlib.LPSlack.proj_image_lpFeasible
#print axioms Optimlib.LPSlack.inner_cost
#print axioms Optimlib.LPSlack.adjoint_op
#print axioms Optimlib.LPSlack.lpDualFeasible_eq
#print axioms Optimlib.LPSlack.optimalValue_eq
#print axioms Optimlib.LPSlack.strong_duality
#print axioms Optimlib.IntegerPolyhedron.strong_duality_of_recessionCone
#print axioms Optimlib.Examples.IntegerHull.halfplane_optimal_line
#print axioms Optimlib.Examples.IntegerHull.negative_cost_ray
#print axioms Optimlib.Examples.IntegerHull.identity_tu
#print axioms Optimlib.Examples.IntegerHull.infeasible_interval
#print axioms Optimlib.Examples.IntegerHull.mem_unit_interval
#print axioms Optimlib.Examples.IntegerHull.fractional_optimum
#print axioms Optimlib.Examples.IntegerHull.slack_and_dual_sign
#print axioms Optimlib.Examples.IntegerHull.common_optimum_and_dual
#print axioms Optimlib.Examples.IntegerHull.box
#print axioms Optimlib.Examples.IntegerHull.image_box
#print axioms Optimlib.Examples.IntegerHull.exhaustive_list
#print axioms Optimlib.Examples.IntegerHull.incomplete_list_gap
