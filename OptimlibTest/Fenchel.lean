/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples

private noncomputable def twice : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id

private theorem twice_apply (x : ℝ) : twice x = 2 * x := rfl

private theorem ray_proper : IsProperFunction (convexIndicator (Ioi (1 : ℝ))) :=
  isProperFunction_convexIndicator_iff.mpr ⟨2, by norm_num⟩

private theorem coe_proper : IsProperFunction (fun z : ℝ => (z : EReal)) :=
  ⟨EReal.coe_ne_bot, 0, EReal.coe_ne_top _⟩

/-- The open ray excludes the endpoint that would minimize `2x`. -/
theorem fenchel_primal_not_attained :
    let p := fun x => convexIndicator (Ioi (1 : ℝ)) x + (twice x : EReal)
    (⨅ x, p x) = ↑(2 : ℝ) ∧ ¬ ∃ x, p x = ⨅ z, p z := by
  intro p
  have hgt (x : ℝ) : (↑(2 : ℝ) : EReal) < p x := by
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [show p x = ↑(2 * x) by simp [p, hx, twice_apply], EReal.coe_lt_coe_iff]
      linarith [mem_Ioi.mp hx]
    · simp [p, hx, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have he : (⨅ x, p x) = ↑(2 : ℝ) := by
    refine le_antisymm ?_ (le_iInf fun x => (hgt x).le)
    rw [← EReal.le_of_forall_lt_iff_le]
    intro t ht
    rw [EReal.coe_lt_coe_iff] at ht
    refine (iInf_le p (t / 2)).trans ?_
    have hx : t / 2 ∈ Ioi (1 : ℝ) := by rw [mem_Ioi]; linarith
    simp only [p, convexIndicator_of_mem hx, zero_add, twice_apply, show 2 * (t / 2) = t by ring,
      le_refl]
  rw [he]
  exact ⟨rfl, fun ⟨x, hx⟩ => (hgt x).ne' hx⟩

/-- Strong duality and dual attainment do not require a primal minimizer. -/
theorem fenchel_open_ray :
    let f := convexIndicator (Ioi (1 : ℝ))
    let g := fun z : ℝ => (z : EReal)
    (⨆ y, fenchelDual f g twice y) = ↑(2 : ℝ) ∧ ∃ y, fenchelDual f g twice y = ↑(2 : ℝ) := by
  intro f g
  have hcf : Convex ℝ (realEpigraph f) := by
    have he : realEpigraph f = Ioi 1 ×ˢ Ici 0 := by
      ext ⟨x, t⟩
      by_cases hx : x ∈ Ioi (1 : ℝ) <;> simp [f, mem_realEpigraph, hx]
    rw [he]
    exact (convex_Ioi _).prod (convex_Ici _)
  have hcg : Convex ℝ (realEpigraph g) := by
    rintro ⟨x, r⟩ hx ⟨z, t⟩ hz a b ha hb _
    simp only [mem_realEpigraph, g, EReal.coe_le_coe_iff, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul] at hx hz ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hz hb)
  have hp : (⨅ x, f x + g (twice x)) = ↑(2 : ℝ) := fenchel_primal_not_attained.1
  obtain ⟨he, ha⟩ := fenchelRockafellar twice ray_proper coe_proper hcf hcg
    ⟨2, by norm_num, EReal.coe_ne_top _, continuous_coe_real_ereal.continuousAt⟩
    (hp.trans_ne (EReal.coe_ne_bot _))
  exact ⟨he.symm.trans hp, ha.imp fun _ h => h.trans hp⟩

/-- `y = 1` attains the dual value. Using `A* y` instead of `-A* y` fails. -/
theorem fenchel_adjoint_sign :
    let f := convexIndicator (Ioi (1 : ℝ))
    let g := fun z : ℝ => (z : EReal)
    fenchelDual f g twice 1 = ↑(2 : ℝ) ∧
      -fenchelConjugate f (twice.adjoint 1) - fenchelConjugate g 1 < ↑(2 : ℝ) := by
  intro f g
  have hg : fenchelConjugate g 1 = 0 := by
    simp [fenchelConjugate, g]
  constructor
  · refine le_antisymm ((fenchelWeakDuality twice ray_proper coe_proper 1).trans_eq
      fenchel_primal_not_attained.1) ?_
    rw [fenchelDual, hg, sub_zero, EReal.le_neg, ← EReal.coe_neg,
      fenchelConjugate_le_coe_iff]
    intro x
    by_cases hx : x ∈ Ioi (1 : ℝ)
    · rw [inner_neg_left, LinearMap.adjoint_inner_left, Real.inner_apply, twice_apply,
        one_mul, show f x = 0 from convexIndicator_of_mem hx, EReal.coe_nonpos]
      linarith [mem_Ioi.mp hx]
    · simp [f, hx]
  · rw [hg, sub_zero, EReal.neg_lt_comm]
    refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate f 2 _)
    rw [LinearMap.adjoint_inner_left, Real.inner_apply, twice_apply,
      show f 2 = 0 from convexIndicator_of_mem (by norm_num), sub_zero,
      ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    norm_num

end Optimlib.Examples

#print axioms Optimlib.fenchelDual
#print axioms Optimlib.fenchelWeakDuality
#print axioms Optimlib.fenchelRockafellar
#print axioms Optimlib.Examples.fenchel_primal_not_attained
#print axioms Optimlib.Examples.fenchel_open_ray
#print axioms Optimlib.Examples.fenchel_adjoint_sign
