/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Douglas–Rachford splitting: a fixed point is not the primal solution

An example of the splitting framework of Bauschke and Combettes, *Convex Analysis
and Monotone Operator Theory in Hilbert Spaces* (2nd ed., 2017). Both functions are
finite, and the step length is one. We compute both proximal maps before applying
the general convergence theorem.
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.BauschkeCombettes2017

noncomputable def f (x : ℝ) : EReal := ↑(x ^ 2 / 2 : ℝ)
noncomputable def g (x : ℝ) : EReal := ↑(-x)

private theorem proper_f : IsProperFunction f :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private theorem proper_g : IsProperFunction g :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

private theorem convex_f : Convex ℝ (realEpigraph f) := by
  have hc := convexOn_quadraticObjective (Q := ContinuousLinearMap.id ℝ ℝ)
    (fun x => real_inner_self_nonneg) 0
  simpa only [realEpigraph, f, EReal.coe_le_coe_iff, Set.mem_univ, true_and,
    quadraticObjective, ContinuousLinearMap.id_apply, inner_zero_left, sub_zero,
    Real.inner_apply, pow_two, div_eq_inv_mul, mul_one] using hc.convex_epigraph

private theorem convex_g : Convex ℝ (realEpigraph g) := by
  intro x hx y hy a b ha hb _
  simp only [Set.mem_ofPred_eq, realEpigraph, g, EReal.coe_le_coe_iff, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at *
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]

private theorem closed_f : LowerSemicontinuous f :=
  (continuous_coe_real_ereal.comp (show Continuous fun x : ℝ => x ^ 2 / 2 by fun_prop)).lowerSemicontinuous

private theorem closed_g : LowerSemicontinuous g :=
  (continuous_coe_real_ereal.comp continuous_neg).lowerSemicontinuous

theorem prox_f (z : ℝ) : prox f 1 z = z / 2 := by
  apply (prox_eq_iff proper_f convex_f closed_f one_pos z _).mpr
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun y => ?_⟩
  simp only [f, inv_one, one_smul, Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  nlinarith only [sq_nonneg (y - z / 2)]

theorem prox_g (z : ℝ) : prox g 1 z = z + 1 := by
  apply (prox_eq_iff proper_g convex_g closed_g one_pos z _).mpr
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun y => ?_⟩
  simp only [g, inv_one, one_smul, Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

noncomputable def step := douglasRachford (prox f 1) (prox g 1)

theorem step_eq (z : ℝ) : step z = z / 2 + 1 := by
  simp only [step, douglasRachford, reflectedResolvent, prox_f, prox_g]
  ring

theorem limits : Tendsto (fun n => step^[n] 0) atTop (𝓝 2) ∧
    Tendsto (fun n => prox f 1 (step^[n] 0)) atTop (𝓝 1) := by
  have hp : step 2 = 2 := by norm_num [step_eq]
  obtain ⟨q, hq, h, hs⟩ := exists_tendsto_douglasRachford
    (isFirmlyNonexpansive_prox proper_f convex_f closed_f one_pos)
    (isFirmlyNonexpansive_prox proper_g convex_g closed_g one_pos) hp 0
  change step q = q at hq
  rw [step_eq] at hq
  have he : q = 2 := by linarith
  rw [he] at h hs
  rw [prox_f, show (2 : ℝ) / 2 = 1 by norm_num] at hs
  exact ⟨h, hs⟩

/-- Completing the square confirms the unique solution and rules out the state limit. -/
theorem minimum (x : ℝ) : IsMinOn (f + g) Set.univ x ↔ x = 1 := by
  rw [isMinOn_univ_iff]
  simp only [Pi.add_apply, f, g, ← EReal.coe_add, EReal.coe_le_coe_iff]
  constructor
  · intro hx
    nlinarith [hx 1]
  · rintro rfl y
    nlinarith [sq_nonneg (y - 1)]

theorem shadow_only : IsMinOn (f + g) Set.univ (prox f 1 2) ∧ ¬ IsMinOn (f + g) Set.univ 2 :=
  ⟨isMinOn_add_of_douglasRachford_fixedPoint proper_f proper_g convex_f convex_g closed_f closed_g
    one_pos (show step 2 = 2 by norm_num [step_eq]), by norm_num [minimum]⟩

end Optimlib.Examples.BauschkeCombettes2017

#print axioms Optimlib.Examples.BauschkeCombettes2017.f
#print axioms Optimlib.Examples.BauschkeCombettes2017.g
#print axioms Optimlib.Examples.BauschkeCombettes2017.step
#print axioms Optimlib.Examples.BauschkeCombettes2017.prox_f
#print axioms Optimlib.Examples.BauschkeCombettes2017.prox_g
#print axioms Optimlib.Examples.BauschkeCombettes2017.step_eq
#print axioms Optimlib.Examples.BauschkeCombettes2017.limits
#print axioms Optimlib.Examples.BauschkeCombettes2017.minimum
#print axioms Optimlib.Examples.BauschkeCombettes2017.shadow_only
