/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

open Set

/-- The projection forgets an arbitrary Boolean coordinate. -/
theorem forget_indicator (S : Set ℝ) :
    Prod.fst '' minimizers Prod.fst (S ×ˢ (univ : Set Bool)) = minimizers id S := by
  refine image_minimizers_eq_of_image_eq ?_ (fun _ _ => rfl)
  ext x
  exact ⟨by rintro ⟨p, hp, rfl⟩; exact hp.1, fun hx => ⟨(x, true), ⟨hx, trivial⟩, rfl⟩⟩

theorem constant_can_add_minimizers :
    (1 : ℝ) ∈ minimizers (fun _ => 0) (Icc 0 1) ∧
      (1 : ℝ) ∉ minimizers id (Icc 0 1) := by
  refine ⟨⟨by simp, isMinOn_iff.mpr fun _ _ => le_rfl⟩, fun h => ?_⟩
  exact one_pos.not_ge (isMinOn_iff.mp h.2 0 (by simp))

private noncomputable def jump (x : ℝ) : ℝ := if x ≤ 0 then x else x + 1

/-- The attained values lie on the upper branch, but their infimum does not. -/
theorem jump_at_infimum :
    StrictMonoOn jump (id '' Ioo (0 : ℝ) 1) ∧
    minimizers (jump ∘ id) (Ioo 0 1) = minimizers id (Ioo 0 1) ∧
    optimalValue id (Ioo (0 : ℝ) 1) = 0 ∧ jump 0 = 0 ∧
    optimalValue (jump ∘ id) (Ioo 0 1) = 1 := by
  have mono : StrictMonoOn jump (id '' Ioo (0 : ℝ) 1) := by
    rw [image_id]
    intro x hx y hy h
    simpa [jump, hx.1.not_ge, hy.1.not_ge] using h
  have hv : optimalValue id (Ioo (0 : ℝ) 1) = (↑(0 : ℝ) : EReal) := by
    refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x hx => EReal.coe_le_coe hx.1.le)
    by_contra! h
    obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real
      (lt_min h (EReal.coe_lt_coe_iff.mpr zero_lt_one))
    have hm : r ∈ Ioo (0 : ℝ) 1 :=
      ⟨EReal.coe_lt_coe_iff.mp hr, EReal.coe_lt_coe_iff.mp (lt_min_iff.mp hr').2⟩
    exact (lt_min_iff.mp hr').1.not_ge (optimalValue_le id hm)
  refine ⟨mono, minimizers_comp_strictMonoOn mono, by simpa using hv, by simp [jump], ?_⟩
  have hπ : id '' Ioo (0 : ℝ) 1 = Ioo 0 1 := image_id _
  calc
    _ = optimalValue (fun x => 1 * id x + 1) (Ioo (0 : ℝ) 1) := by
      apply optimalValue_eq_of_image_eq hπ
      intro x hx
      simp [jump, hx.1.not_ge]
    _ = 1 := by simpa using optimalValue_affine zero_lt_one 1 hv

theorem unbounded_epigraph :
    optimalValue Prod.snd {p : ℝ × ℝ | p.1 ∈ univ ∧ id p.1 ≤ p.2} = ⊥ ∧
    optimalValue (fun x : ℝ => 2 * id x + 1) univ = ⊥ := by
  have hv : optimalValue id (univ : Set ℝ) = ⊥ := by
    apply eq_bot_iff.mpr
    by_contra! h
    obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
    exact hr.not_ge (optimalValue_le id (mem_univ r))
  exact ⟨(optimalValue_epigraph id _).trans hv, optimalValue_affine_eq_bot (a := 2) (by norm_num) 1 hv⟩

theorem empty_epigraph (f : ℝ → ℝ) (a b : ℝ) :
    optimalValue Prod.snd {p : ℝ × ℝ | p.1 ∈ (∅ : Set ℝ) ∧ f p.1 ≤ p.2} = ⊤ ∧
    optimalValue (fun x => a * f x + b) ∅ = ⊤ := by
  rw [optimalValue_epigraph]
  simp

theorem unattained_epigraph :
    optimalValue Prod.snd {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ id p.1 ≤ p.2} = 0 ∧
    minimizers Prod.snd {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ id p.1 ≤ p.2} = ∅ := by
  have hv := jump_at_infimum.2.2.1
  refine ⟨(optimalValue_epigraph id _).trans hv, eq_empty_of_forall_notMem ?_⟩
  rintro ⟨x, t⟩ h
  have hm := ((mem_minimizers_epigraph_iff id _ x t).mp h).1
  have he := (mem_minimizers_iff_optimalValue.mp hm).2
  exact hm.1.1.ne (EReal.coe_eq_coe_iff.mp (by simpa [hv] using he))

theorem epigraph_slack :
    let T := {p : ℝ × ℝ | p.1 ∈ ({0} : Set ℝ) ∧ id p.1 ≤ p.2}
    (0, 1) ∈ T ∧ (0, 1) ∉ minimizers Prod.snd T := by
  refine ⟨⟨rfl, zero_le_one⟩, fun h => ?_⟩
  exact one_ne_zero ((mem_minimizers_epigraph_iff id _ 0 1).mp h).2

end Optimlib.Examples

#print axioms Optimlib.values_eq_of_image_eq
#print axioms Optimlib.optimalValue_eq_of_image_eq
#print axioms Optimlib.mem_minimizers_iff_of_image_eq
#print axioms Optimlib.image_minimizers_eq_of_image_eq
#print axioms Optimlib.minimizers_comp_strictMonoOn
#print axioms Optimlib.optimalValue_affine
#print axioms Optimlib.optimalValue_affine_eq_bot
#print axioms Optimlib.optimalValue_epigraph
#print axioms Optimlib.mem_minimizers_epigraph_iff
#print axioms Optimlib.image_fst_minimizers_epigraph
#print axioms Optimlib.Examples.forget_indicator
#print axioms Optimlib.Examples.constant_can_add_minimizers
#print axioms Optimlib.Examples.jump_at_infimum
#print axioms Optimlib.Examples.unbounded_epigraph
#print axioms Optimlib.Examples.empty_epigraph
#print axioms Optimlib.Examples.unattained_epigraph
#print axioms Optimlib.Examples.epigraph_slack
