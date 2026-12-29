/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Basic

/-!
# Reformulating real optimization problems

An exact parametrization preserves the set of attainable costs. An increasing
change of cost preserves the minimizers, but need not preserve an unattained
infimum. The epigraph lift preserves the infimum even though it adds costs.
-/

public section

set_option autoImplicit false

namespace Optimlib

open Set

section Image

variable {X Y : Type*} {π : Y → X} {T : Set Y} {S : Set X} {f : X → ℝ} {g : Y → ℝ}

theorem values_eq_of_image_eq (hπ : π '' T = S) (hg : ∀ y ∈ T, g y = f (π y)) :
    g '' T = f '' S := by
  rw [← hπ, image_image]
  exact image_congr hg

theorem optimalValue_eq_of_image_eq (hπ : π '' T = S) (hg : ∀ y ∈ T, g y = f (π y)) :
    optimalValue g T = optimalValue f S := by
  rw [← hπ, optimalValue, optimalValue, iInf_image]
  exact iInf_congr fun y => iInf_congr fun hy => congrArg (fun a : ℝ => (a : EReal)) (hg y hy)

/-- The point upstairs must be feasible, even if its projection is optimal. -/
theorem mem_minimizers_iff_of_image_eq {y : Y} (hπ : π '' T = S)
    (hg : ∀ y ∈ T, g y = f (π y)) :
    y ∈ minimizers g T ↔ y ∈ T ∧ π y ∈ minimizers f S := by
  rw [mem_minimizers_iff_optimalValue, mem_minimizers_iff_optimalValue,
    optimalValue_eq_of_image_eq hπ hg]
  refine and_congr_right fun hy => ?_
  rw [hg y hy, and_iff_right (hπ ▸ mem_image_of_mem π hy : π y ∈ S)]

theorem image_minimizers_eq_of_image_eq (hπ : π '' T = S) (hg : ∀ y ∈ T, g y = f (π y)) :
    π '' minimizers g T = minimizers f S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ((mem_minimizers_iff_of_image_eq hπ hg).mp hy).2
  · intro hx
    obtain ⟨y, hy, rfl⟩ := show x ∈ π '' T by rw [hπ]; exact hx.1
    exact ⟨y, (mem_minimizers_iff_of_image_eq hπ hg).mpr ⟨hy, hx⟩, rfl⟩

end Image

section Objective

variable {X : Type*} {f : X → ℝ} {S : Set X} {φ : ℝ → ℝ} {a b p : ℝ}

/-- Strict monotonicity is only needed on the attainable costs. -/
theorem minimizers_comp_strictMonoOn (h : StrictMonoOn φ (f '' S)) :
    minimizers (φ ∘ f) S = minimizers f S := by
  ext x
  rw [mem_minimizers_iff, mem_minimizers_iff, isMinOn_iff, isMinOn_iff]
  refine and_congr_right fun hx => forall_congr' fun y => forall_congr' fun hy => ?_
  exact h.le_iff_le (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

private theorem affine_lower_iff (ha : 0 < a) (r : ℝ) :
    (r : EReal) ≤ optimalValue (fun x => a * f x + b) S ↔
      (↑((r - b) / a) : EReal) ≤ optimalValue f S := by
  simp only [le_optimalValue_iff, EReal.coe_le_coe_iff, div_le_iff₀ ha,
    sub_le_iff_le_add, mul_comm a]

/-- Positive affine rescaling of a finite infimum does not require attainment. -/
theorem optimalValue_affine (ha : 0 < a) (b : ℝ) (hv : optimalValue f S = (p : EReal)) :
    optimalValue (fun x => a * f x + b) S = (↑(a * p + b) : EReal) := by
  have h (r : ℝ) : (r : EReal) ≤ optimalValue (fun x => a * f x + b) S ↔
      (r : EReal) ≤ (↑(a * p + b) : EReal) := by
    rw [affine_lower_iff ha, hv, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff,
      div_le_iff₀ ha, sub_le_iff_le_add, mul_comm p]
  refine le_antisymm ?_ ((h _).mpr le_rfl)
  by_contra! ht
  obtain ⟨r, hr, hr'⟩ := EReal.exists_between_coe_real ht
  exact hr.not_ge ((h r).mp hr'.le)

theorem optimalValue_affine_eq_bot (ha : 0 < a) (b : ℝ) (hv : optimalValue f S = ⊥) :
    optimalValue (fun x => a * f x + b) S = ⊥ := by
  apply eq_bot_iff.mpr
  by_contra! h
  obtain ⟨r, _, hr⟩ := EReal.exists_between_coe_real h
  have hl := (affine_lower_iff ha r).mp hr.le
  rw [hv] at hl
  exact (EReal.coe_ne_bot _) (eq_bot_iff.mpr hl)

end Objective

section Epigraph

variable {X : Type*} (f : X → ℝ) (S : Set X)

/-- Minimizing the height of the epigraph preserves the extended infimum. -/
theorem optimalValue_epigraph :
    optimalValue Prod.snd {p : X × ℝ | p.1 ∈ S ∧ f p.1 ≤ p.2} = optimalValue f S := by
  apply le_antisymm
  · exact le_optimalValue_iff.mpr fun x hx =>
      optimalValue_le Prod.snd (x := (x, f x)) ⟨hx, le_rfl⟩
  · exact le_optimalValue_iff.mpr fun p hp =>
      (optimalValue_le f hp.1).trans (EReal.coe_le_coe hp.2)

/-- At every optimal pair the height constraint is tight. -/
theorem mem_minimizers_epigraph_iff (x : X) (t : ℝ) :
    (x, t) ∈ minimizers Prod.snd {p : X × ℝ | p.1 ∈ S ∧ f p.1 ≤ p.2} ↔
      x ∈ minimizers f S ∧ t = f x := by
  constructor
  · rintro ⟨⟨hx, hxt⟩, hm⟩
    have h : ∀ y ∈ S, t ≤ f y := fun y hy => isMinOn_iff.mp hm (y, f y) ⟨hy, le_rfl⟩
    exact ⟨⟨hx, isMinOn_iff.mpr fun y hy => le_trans hxt (h y hy)⟩, le_antisymm (h x hx) hxt⟩
  · rintro ⟨⟨hx, hm⟩, rfl⟩
    exact ⟨⟨hx, le_rfl⟩, isMinOn_iff.mpr fun p hp => (hm hp.1).trans hp.2⟩

theorem image_fst_minimizers_epigraph :
    Prod.fst '' minimizers Prod.snd {p : X × ℝ | p.1 ∈ S ∧ f p.1 ≤ p.2} = minimizers f S := by
  ext x
  constructor
  · rintro ⟨⟨x, t⟩, hx, rfl⟩
    exact ((mem_minimizers_epigraph_iff f S x t).mp hx).1
  · exact fun hx => ⟨(x, f x), (mem_minimizers_epigraph_iff f S x _).mpr ⟨hx, rfl⟩, rfl⟩

end Epigraph

end Optimlib
