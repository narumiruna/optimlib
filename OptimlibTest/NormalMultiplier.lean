/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

private theorem multiplier_regular_singleton (w : ℝ) : w ∈ regularNormalConeAt {0} 0 := by
  apply mem_regularNormalConeAt_of_inner_nonpos rfl
  rintro y (rfl : y = 0)
  simp

private theorem multiplier_clarke_tangent_singleton :
    ((⊥ : Submodule ℝ ℝ) : Set ℝ) = clarkeTangentConeAt {0} 0 := by
  ext d
  rw [SetLike.mem_coe, Submodule.mem_bot]
  constructor
  · rintro rfl
    refine ⟨rfl, fun y _ hy t _ => ⟨fun _ => 0, tendsto_const_nhds, ?_⟩⟩
    exact Filter.Eventually.of_forall fun n => by simpa using hy n
  · intro hd
    exact real_inner_self_nonpos.mp (inner_nonpos_of_mem_regularNormalConeAt
      (multiplier_regular_singleton d) (clarkeTangentConeAt_subset_posTangentConeAt _ _ hd))

/-- Minimizing the identity subject to `x = 0` fixes the sign of all three multipliers. -/
theorem normalMultiplier_identity_singleton :
    normalMultiplierSet id (ContinuousLinearMap.id ℝ ℝ) 0 (regularNormalConeAt {0} 0) = {-1} ∧
      normalMultiplierSet id (ContinuousLinearMap.id ℝ ℝ) 0 (limitingNormalConeAt {0} 0) = {-1} ∧
      normalMultiplierSet id (ContinuousLinearMap.id ℝ ℝ) 0 (clarkeNormalConeAt {0} 0) = {-1} := by
  have hm : IsMinOn id (id ⁻¹' ({0} : Set ℝ)) 0 := fun _ hx => (Set.mem_singleton_iff.mp hx).ge
  obtain ⟨w, hr, hl, hc⟩ := exists_unique_normalMultiplier (F := id) (S := {0}) (x := (0 : ℝ))
    rfl differentiableAt_id hm.isLocalMinOn (ContinuousLinearMap.id ℝ ℝ) ⊥
    multiplier_clarke_tangent_singleton (fun z => ⟨z, 0, Submodule.zero_mem _, (add_zero z).symm⟩)
    (fun _ hd => hd)
  have hw : w = -1 := by
    simpa [Real.inner_apply] using
      eq_neg_of_add_eq_zero_right ((Set.eq_singleton_iff_unique_mem.mp hr).1.2 1)
  subst w
  exact ⟨hr, hl, hc⟩

/-- At the left endpoint of the positive ray, no nonzero tangent can be critical for `id`. -/
theorem normalMultiplier_critical_ray {d : ℝ} (hd : d ∈ posTangentConeAt (Set.Ici 0) 0)
    (hle : d ≤ 0) : d = 0 := by
  have hm : IsMinOn id (id ⁻¹' Set.Ici (0 : ℝ)) 0 := fun _ hx => hx
  simpa using fderiv_eq_zero_of_lifted_tangent (F := id) (S := Set.Ici 0)
    differentiableAt_id hm.isLocalMinOn (ContinuousLinearMap.id ℝ ℝ) (fun _ h => h)
    (d := d) hd (by simpa using hle)

/-- With constant zero constraint and objective, nondegeneracy fails and every real
number is a regular multiplier. -/
theorem normalMultiplier_constant_degenerate :
    (¬ ∀ z : ℝ, ∃ d : ℝ, ∃ l ∈ clarkeTangentConeAt {0} (0 : ℝ),
      z = (0 : ℝ →L[ℝ] ℝ) d + l) ∧
    normalMultiplierSet (fun _ : ℝ => 0) (0 : ℝ →L[ℝ] ℝ) 0 (regularNormalConeAt {0} 0) =
      Set.univ := by
  constructor
  · intro h
    obtain ⟨d, l, hl, he⟩ := h 1
    rw [← multiplier_clarke_tangent_singleton, SetLike.mem_coe, Submodule.mem_bot] at hl
    simp [hl] at he
  · refine Set.eq_univ_of_forall fun w => ⟨multiplier_regular_singleton w, ?_⟩
    simp

end Optimlib.Examples

#print axioms Optimlib.normalMultiplierSet
#print axioms Optimlib.fderiv_eq_zero_of_lifted_tangent
#print axioms Optimlib.exists_unique_normalMultiplier
#print axioms Optimlib.Examples.normalMultiplier_identity_singleton
#print axioms Optimlib.Examples.normalMultiplier_critical_ray
#print axioms Optimlib.Examples.normalMultiplier_constant_degenerate
