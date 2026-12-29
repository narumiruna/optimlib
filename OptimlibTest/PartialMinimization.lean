/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples

noncomputable def squareAddExp (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + Real.exp p.2

theorem convexOn_squareAddExp : ConvexOn ℝ univ squareAddExp := by
  have hsq : ConvexOn ℝ univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  exact (hsq.comp_linearMap (LinearMap.fst ℝ ℝ ℝ)).add
    (convexOn_exp.comp_linearMap (LinearMap.snd ℝ ℝ ℝ))

theorem partialValue_squareAddExp (x : ℝ) :
    partialValue squareAddExp univ x = (↑(x ^ 2) : EReal) := by
  apply le_antisymm
  · apply (mem_realEpigraph_partialValue_iff (F := squareAddExp) (C := univ)
      (x := x) (t := x ^ 2)).mpr
    intro ε hε
    refine ⟨Real.log (ε / 2), mem_univ _, ?_⟩
    exact add_lt_add_right ((Real.exp_log (half_pos hε)).trans_lt (half_lt_self hε)) _
  · exact le_optimalValue_iff.mpr fun y _ =>
      EReal.coe_le_coe (le_add_of_nonneg_right (Real.exp_pos y).le)

/-- The real version applies with a different lower bound on each fiber. -/
theorem convexOn_partialValue_squareAddExp :
    ConvexOn ℝ univ (fun x => (partialValue squareAddExp univ x).toReal) := by
  have hdom : effectiveDomain (partialValue squareAddExp univ) = univ := by
    rw [effectiveDomain_partialValue]
    exact eq_univ_of_forall fun x => ⟨(x, 0), mem_univ _, rfl⟩
  rw [← hdom]
  exact convexOn_partialValue_toReal convexOn_squareAddExp fun x _ =>
    ⟨x ^ 2, fun y _ => le_add_of_nonneg_right (Real.exp_pos y).le⟩

/-- The epigraph contains its lower edge, but no feasible witness projects to it. -/
theorem squareAddExp_unattained (x : ℝ) :
    (x, x ^ 2) ∈ realEpigraph (partialValue squareAddExp univ) ∧
      ¬ ∃ y, squareAddExp (x, y) ≤ x ^ 2 := by
  refine ⟨(partialValue_squareAddExp x).le, ?_⟩
  rintro ⟨y, hy⟩
  exact (lt_add_of_pos_right (x ^ 2) (Real.exp_pos y)).not_ge hy

/-- Even a global minimum of the value function need not lift to a joint minimum. -/
theorem squareAddExp_no_lift :
    IsMinOn (partialValue squareAddExp univ) univ 0 ∧
      ¬ ∃ y, (0, y) ∈ minimizers squareAddExp univ := by
  constructor
  · rw [isMinOn_univ_iff]
    intro x
    rw [partialValue_squareAddExp, partialValue_squareAddExp, EReal.coe_le_coe_iff]
    simpa using sq_nonneg x
  · rintro ⟨y, hy⟩
    have h := (mem_minimizers_iff_optimalValue.mp (mem_minimizers_iff_partialValue.mp hy).2).2
    exact (squareAddExp_unattained 0).2 ⟨y, EReal.coe_le_coe_iff.mp
      (h.ge.trans (partialValue_squareAddExp 0).le)⟩

/-- The same linear objective gives both infinite values on different fibers. -/
theorem linearFiber_extremes :
    let C := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
    partialValue Prod.snd C 1 = ⊥ ∧ partialValue Prod.snd C 0 = ⊤ := by
  intro C
  constructor
  · exact partialValue_eq_bot_iff.mpr fun r =>
      ⟨r - 1, ⟨zero_lt_one (α := ℝ), mem_univ _⟩, sub_lt_self r zero_lt_one⟩
  · simp [partialValue_eq_top_iff, C]

def expRegion : Set (ℝ × ℝ) := {p | Real.exp p.2 ≤ p.1}

theorem expRegion_closed_convex : IsClosed expRegion ∧ Convex ℝ expRegion := by
  refine ⟨isClosed_le continuous_snd.rexp continuous_fst, ?_⟩
  simpa [expRegion] using
    convexOn_exp.convex_epigraph.linear_preimage (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap

theorem expRegion_projection : Prod.fst '' expRegion = Ioi 0 := by
  ext x
  constructor
  · rintro ⟨⟨_, y⟩, hy, rfl⟩
    exact (Real.exp_pos y).trans_le hy
  · intro hx
    exact ⟨(x, Real.log x), (Real.exp_log hx).le, rfl⟩

theorem partialValue_expRegion :
    partialValue (fun _ => 0) expRegion = convexIndicator (Ioi 0) := by
  funext x
  by_cases hx : 0 < x
  · rw [convexIndicator_of_mem hx]
    have h : Real.log x ∈ minimizers (fun _ => 0) {y | (x, y) ∈ expRegion} :=
      ⟨(Real.exp_log hx).le, fun _ _ => le_refl (0 : ℝ)⟩
    exact (mem_minimizers_iff_optimalValue.mp h).2.trans EReal.coe_zero
  · rw [convexIndicator_of_notMem hx, partialValue_eq_top_iff]
    rintro ⟨y, hy⟩
    exact hx ((Real.exp_pos y).trans_le hy)

/-- Closed convex constraints and a constant objective do not imply a closed
value epigraph. The zero sublevel omits the limit point `0`. -/
theorem expRegion_not_lowerSemicontinuous :
    ¬ LowerSemicontinuous (partialValue (fun _ => 0) expRegion) := by
  rw [partialValue_expRegion]
  intro h
  have hc := lowerSemicontinuous_iff_isClosed_preimage.mp h 0
  have he : convexIndicator (Ioi (0 : ℝ)) ⁻¹' Iic 0 = Ioi 0 := by
    ext x
    by_cases hx : x ∈ Ioi (0 : ℝ) <;> simp [hx]
  rw [he] at hc
  have hzero : (0 : ℝ) ∈ closure (Ioi 0) := by rw [closure_Ioi]; exact self_mem_Ici
  rw [hc.closure_eq] at hzero
  exact lt_irrefl (0 : ℝ) hzero

theorem expRegion_convex_nonclosed_epigraph :
    let v := partialValue (fun _ => 0) expRegion
    Convex ℝ (realEpigraph v) ∧ ¬ IsClosed (realEpigraph v) :=
  ⟨convex_realEpigraph_partialValue (convexOn_const 0 expRegion_closed_convex.2),
    fun h => expRegion_not_lowerSemicontinuous
      (lowerSemicontinuous_iff_isClosed_realEpigraph.mpr h)⟩

end Optimlib.Examples

#print axioms Optimlib.partialValue
#print axioms Optimlib.partialValue_lt_coe_iff
#print axioms Optimlib.partialValue_eq_top_iff
#print axioms Optimlib.partialValue_eq_bot_iff
#print axioms Optimlib.effectiveDomain_partialValue
#print axioms Optimlib.mem_minimizers_iff_partialValue
#print axioms Optimlib.mem_realEpigraph_partialValue_iff
#print axioms Optimlib.convex_realEpigraph_partialValue
#print axioms Optimlib.convexOn_partialValue_toReal
#print axioms Optimlib.Examples.squareAddExp
#print axioms Optimlib.Examples.convexOn_squareAddExp
#print axioms Optimlib.Examples.partialValue_squareAddExp
#print axioms Optimlib.Examples.convexOn_partialValue_squareAddExp
#print axioms Optimlib.Examples.squareAddExp_unattained
#print axioms Optimlib.Examples.squareAddExp_no_lift
#print axioms Optimlib.Examples.linearFiber_extremes
#print axioms Optimlib.Examples.expRegion
#print axioms Optimlib.Examples.expRegion_closed_convex
#print axioms Optimlib.Examples.expRegion_projection
#print axioms Optimlib.Examples.partialValue_expRegion
#print axioms Optimlib.Examples.expRegion_not_lowerSemicontinuous
#print axioms Optimlib.Examples.expRegion_convex_nonclosed_epigraph
