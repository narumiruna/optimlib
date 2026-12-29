/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ReducedConic

local notation "Ray" => ProperCone.nonneg ℝ ℝ
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

theorem unbounded_ray :
    let A : ℝ →L[ℝ] ℝ := 0
    let j := (coneSpan Ray).subtypeL
    let T := conicFeasible (spanCone Ray) (A.comp j) 0
    RelativeSlater Ray A 0 ∧
      optimalValue (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible Ray A 0) = ⊥ ∧
      minimizers (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible Ray A 0) = ∅ ∧
      optimalValue (fun u => ⟪j.adjoint (-1), u⟫) T = ⊥ ∧
      minimizers (fun u => ⟪j.adjoint (-1), u⟫) T = ∅ ∧
      conicDualFeasible (spanCone Ray) (A.comp j) (j.adjoint (-1)) = ∅ := by
  intro A j T
  have hc : FacialChain A 0 Ray [] Ray := .nil _
  have hv : optimalValue (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible Ray A 0) = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
    have hx : max 0 (-r) ∈ conicFeasible Ray A 0 :=
      ⟨rfl, ProperCone.mem_nonneg.mpr (le_max_left _ _)⟩
    refine hr.not_ge ((optimalValue_le _ hx).trans (EReal.coe_le_coe ?_))
    rw [Real.inner_apply]
    linarith [le_max_right (0 : ℝ) (-r)]
  have hm : minimizers (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible Ray A 0) = ∅ :=
    eq_empty_of_forall_notMem fun _ hx =>
      EReal.coe_ne_bot _ ((mem_minimizers_iff_optimalValue.mp hx).2.symm.trans hv)
  refine ⟨relativeSlater_iff.mpr ⟨1, interior_subset_intrinsicInterior ?_, rfl⟩, hv, hm,
    (hc.optimalValue_eq _).trans hv, image_eq_empty.mp ((hc.image_minimizers_eq _).trans hm),
    eq_empty_of_forall_notMem ?_⟩
  · change (1 : ℝ) ∈ interior (Ici 0)
    simp
  · intro y hy
    have hn := ProperCone.mem_innerDual.mp (mem_reduced_dual_iff.mp hy)
      (x := 1) (ProperCone.mem_nonneg.mpr zero_le_one)
    norm_num [A, Real.inner_apply] at hn

section Quadrant

local notation "K" => nonnegOrthant (Fin 2)
local notation "A" => ContinuousLinearMap.id ℝ Plane
local notation "e" => (!₂[1, 0] : Plane)
local notation "rhs" => (!₂[0, 2] : Plane)
local notation "cost" => (!₂[1, 3] : Plane)
local notation "F" => supportFace K e
local notation "j" => Submodule.subtypeL (coneSpan F)
local notation "T" => conicFeasible (spanCone F) (ContinuousLinearMap.comp A j) rhs
local notation "R" => conicDualFeasible (spanCone F) (ContinuousLinearMap.comp A j)
  (ContinuousLinearMap.adjoint j cost)

theorem axis_chain : FacialChain A rhs K [e] F ∧ RelativeSlater F A rhs := by
  have he : e ∈ K := by
    rw [mem_nonnegOrthant]
    intro i
    fin_cases i <;> norm_num
  have hc : FacialCertificate K A rhs e := by
    rw [FacialCertificate, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      innerDual_nonnegOrthant]
    refine ⟨he, ?_, e, he, ?_⟩ <;> norm_num [PiLp.inner_apply, Fin.sum_univ_two]
  have h : FacialChain A rhs K [e] F :=
    .cons hc (by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]; exact .nil _)
  have hf : (conicFeasible K A rhs).Nonempty := by
    refine ⟨rhs, rfl, (mem_nonnegOrthant _).mpr ?_⟩
    intro i
    fin_cases i <;> norm_num
  refine ⟨h, (h.terminal_iff hf).mp ?_⟩
  rintro ⟨y, -, hy, z, hz, hp⟩
  have hz0 := (mem_supportFace.mp hz).2
  norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply] at hy hz0
  norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, hy, hz0] at hp

theorem axis_reduction :
    j '' T = {rhs} ∧
      j '' minimizers (fun u => ⟪(j).adjoint cost, u⟫) T = {rhs} ∧
      optimalValue (fun u => ⟪(j).adjoint cost, u⟫) T = ((6 : ℝ) : EReal) ∧
      ¬ Function.Surjective ((A).comp j) ∧
      ∃ y ∈ R, ⟪rhs, y⟫ = 6 ∧ IsMaxOn (fun w => ⟪rhs, w⟫) R y := by
  obtain ⟨h, hs⟩ := axis_chain
  have hx : rhs ∈ conicFeasible K A rhs := by
    refine ⟨rfl, (mem_nonnegOrthant _).mpr ?_⟩
    intro i
    fin_cases i <;> norm_num
  have hm : rhs ∈ minimizers (fun x => ⟪cost, x⟫) (conicFeasible K A rhs) :=
    ⟨hx, isMinOn_iff.mpr fun x h => by rw [show x = rhs from h.1]⟩
  have hv : optimalValue (fun x => ⟪cost, x⟫) (conicFeasible K A rhs) = ((6 : ℝ) : EReal) := by
    rw [(mem_minimizers_iff_optimalValue.mp hm).2]
    norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  refine ⟨h.image_conicFeasible.trans ?_, (h.image_minimizers_eq cost).trans ?_,
    (h.optimalValue_eq cost).trans hv, ?_, reduced_dual_attainment h hs hv⟩
  · ext x
    rw [mem_singleton_iff]
    exact ⟨fun hz => hz.1, by rintro rfl; exact hx⟩
  · ext x
    rw [mem_singleton_iff]
    exact ⟨fun hz => hz.1.1, by rintro rfl; exact hm⟩
  · intro hsurj
    obtain ⟨u, hu⟩ := hsurj e
    have hspan : coneSpan F ≤ (innerSL ℝ e).toLinearMap.ker :=
      Submodule.span_le.mpr fun _ hz => (mem_supportFace.mp hz).2
    have hzero : ⟪e, ((A).comp j) u⟫ = 0 := hspan u.property
    rw [hu, PiLp.inner_apply] at hzero
    norm_num [Fin.sum_univ_two] at hzero

theorem incompatible_maximizer :
    let bad : Plane := !₂[2, 3]
    conicDualFeasible K A cost ⊂ R ∧
      bad ∈ R ∧ IsMaxOn (fun w => ⟪rhs, w⟫) R bad ∧ bad ∉ conicDualFeasible K A cost ∧
      cost ∈ R ∧ IsMaxOn (fun w => ⟪rhs, w⟫) R cost ∧
      cost ∈ conicDualFeasible K A cost ∧
      IsMaxOn (fun w => ⟪rhs, w⟫) (conicDualFeasible K A cost) cost := by
  intro bad
  have hbad : bad ∈ R := by
    rw [mem_reduced_dual_iff, ProperCone.mem_innerDual]
    intro x hx
    have hx0 := (mem_supportFace.mp hx).2
    norm_num [PiLp.inner_apply, Fin.sum_univ_two] at hx0
    norm_num [bad, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply, hx0]
  have hn : bad ∉ conicDualFeasible K A cost := by
    intro hb
    have ht := ProperCone.mem_innerDual.mp hb (x := e) (by
      apply (mem_nonnegOrthant _).mpr
      intro i
      fin_cases i <;> norm_num)
    norm_num [bad, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply] at ht
  obtain ⟨_, _, _, _, y, _, hy, hm⟩ := axis_reduction
  have hmax (z : Plane) (hz : ⟪rhs, z⟫ = 6) : IsMaxOn (fun w => ⟪rhs, w⟫) R z :=
    fun _ hw => (hm hw).trans_eq (hy.trans hz.symm)
  have hgood := hmax cost (by norm_num [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply])
  have horig := axis_chain.1.dual_optimal_of_slack_mem hgood (by simp)
  have hsub := axis_chain.1.conicDualFeasible_subset cost
  refine ⟨⟨hsub, fun h => hn (h hbad)⟩, hbad, hmax bad ?_, hn, hsub horig.1, hgood, horig⟩
  norm_num [bad, PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]

end Quadrant

section Redundant

local notation "B" => ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 2] : Plane)
local notation "p" => (!₂[3, 6] : Plane)

theorem rhs_mem_range : p ∈ (B).range := by
  apply mem_range_of_conicFeasible (K := Ray) (x := 3)
  refine ⟨?_, ProperCone.mem_nonneg.mpr (by norm_num)⟩
  ext i
  fin_cases i <;> norm_num [ContinuousLinearMap.toSpanSingleton_apply]

theorem redundant_equations :
    (∀ x, B x = !₂[x, 2 * x]) ∧ ¬ Function.Surjective B ∧
      Function.Surjective (B).rangeRestrict ∧
      conicFeasible Ray (B).rangeRestrict ⟨p, rhs_mem_range⟩ = {3} := by
  have hB (x : ℝ) : B x = !₂[x, 2 * x] := by
    ext i
    fin_cases i <;> simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]
  refine ⟨hB, ?_, surjective_rangeRestrict B, ?_⟩
  · intro h
    obtain ⟨x, hx⟩ := h !₂[0, 1]
    rw [hB] at hx
    have h0 := congrArg (fun v : Plane => v 0) hx
    have h1 := congrArg (fun v : Plane => v 1) hx
    norm_num at h0 h1
    linarith
  · rw [conicFeasible_rangeRestrict]
    ext x
    rw [mem_singleton_iff]
    constructor
    · intro hx
      simpa [hB] using congrArg (fun v : Plane => v 0) hx.1
    · rintro rfl
      exact ⟨by rw [hB]; norm_num, ProperCone.mem_nonneg.mpr (by norm_num)⟩

theorem range_multiplier :
    let z := (B).rangeRestrict 1
    let q : (B).range := ⟨p, rhs_mem_range⟩
    (B).rangeRestrict.adjoint z = 5 ∧ ⟪q, z⟫ = 15 ∧
      z ∈ minimizers (fun w => -⟪q, w⟫) (conicDualFeasible Ray (B).rangeRestrict 5) ∧
      (B).range.subtypeL z ∈ minimizers (fun w => -⟪p, w⟫) (conicDualFeasible Ray B 5) := by
  intro z q
  have ha : (B).rangeRestrict.adjoint z = 5 := by
    rw [adjoint_rangeRestrict_apply]
    change (B).adjoint (B 1) = 5
    rw [ContinuousLinearMap.adjoint_toSpanSingleton, ContinuousLinearMap.toSpanSingleton_apply,
      one_smul, innerSL_apply_apply, PiLp.inner_apply]
    norm_num [Real.inner_apply, Fin.sum_univ_two]
  have hv : ⟪p, (B).range.subtypeL z⟫ = 15 := by
    change ⟪p, B 1⟫ = 15
    norm_num [ContinuousLinearMap.toSpanSingleton_apply, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_two]
  have he : ⟪q, z⟫ = 15 := (inner_rangeRestrict_rhs B rhs_mem_range z).trans hv
  have hz : z ∈ conicDualFeasible Ray (B).rangeRestrict 5 := by
    change 5 - (B).rangeRestrict.adjoint z ∈ ProperCone.innerDual (Ray : Set ℝ)
    rw [ha, sub_self]
    exact (ProperCone.innerDual (Ray : Set ℝ)).zero_mem
  have hx : (3 : ℝ) ∈ conicFeasible Ray (B).rangeRestrict q := by
    rw [show q = ⟨p, rhs_mem_range⟩ from rfl, redundant_equations.2.2.2]
    exact mem_singleton_self _
  have hx' : (3 : ℝ) ∈ conicFeasible Ray B p :=
    ⟨(rangeRestrict_eq_iff B rhs_mem_range 3).mp hx.1, hx.2⟩
  exact ⟨ha, he, (conic_optimal_of_eq hx hz (by rw [he]; norm_num [Real.inner_apply])).2,
    (conic_optimal_of_eq hx' ((mem_conicDualFeasible_rangeRestrict_iff B z).mp hz)
      (by rw [hv]; norm_num [Real.inner_apply])).2⟩

end Redundant

end Optimlib.Examples.ReducedConic

#print axioms Optimlib.image_conicFeasible_of_image_eq
#print axioms Optimlib.mem_conicDualFeasible_iff_of_image_eq
#print axioms Optimlib.FacialChain.image_conicFeasible
#print axioms Optimlib.FacialChain.optimalValue_eq
#print axioms Optimlib.FacialChain.image_minimizers_eq
#print axioms Optimlib.mem_reduced_dual_iff
#print axioms Optimlib.FacialChain.conicDualFeasible_subset
#print axioms Optimlib.reduced_dual_attainment
#print axioms Optimlib.FacialChain.dual_optimal_of_slack_mem
#print axioms Optimlib.surjective_rangeRestrict
#print axioms Optimlib.mem_range_of_conicFeasible
#print axioms Optimlib.rangeRestrict_eq_iff
#print axioms Optimlib.conicFeasible_rangeRestrict
#print axioms Optimlib.inner_rangeRestrict_rhs
#print axioms Optimlib.adjoint_rangeRestrict_apply
#print axioms Optimlib.mem_conicDualFeasible_rangeRestrict_iff
#print axioms Optimlib.Examples.ReducedConic.unbounded_ray
#print axioms Optimlib.Examples.ReducedConic.axis_chain
#print axioms Optimlib.Examples.ReducedConic.axis_reduction
#print axioms Optimlib.Examples.ReducedConic.incompatible_maximizer
#print axioms Optimlib.Examples.ReducedConic.rhs_mem_range
#print axioms Optimlib.Examples.ReducedConic.redundant_equations
#print axioms Optimlib.Examples.ReducedConic.range_multiplier
