import Optimlib

set_option autoImplicit false

open Optimlib.AuxiliaryRows Finset
open scoped Classical BigOperators

namespace Optimlib.Examples.RowFit

private noncomputable def p (j : ℕ) : ℝ := if j = 0 then 1 else 1 / 2

private theorem schedule : Schedule 1 p := by
  refine ⟨by simp [p], ?_, ?_, by simp⟩
  all_goals
    intro j hj
    have : j = 1 := by simpa using hj
    norm_num [this, p]

theorem mesh_boundary :
    let J := ⌈1 / p 1⌉₊
    J = 2 ∧ 2 * (1 : ℝ) * ((2 : ℝ) ^ (4 * (1 : ℕ)))⁻¹ < 1 / (J : ℝ) := by
  refine ⟨?_, (resolution_bounds (le_refl (2 : ℝ)) (le_refl 1) (le_refl 1)
    (by norm_num) schedule (by norm_num [p])).2.2.1⟩
  norm_num [p, Nat.ceil_eq_iff]

private noncomputable def residual (_ : ℕ) (_ : Unit) (_ : Fin 1) (x : Bool) : ℝ :=
  if x then 0 else 10

theorem one_candidate (J : ℕ) (η : ℝ) :
    (mesh 1 1 J η (fun _ => 1) residual).Covers 1 1 1 p (fun _ => 0) := by
  intro i hi _ α _ h _ _
  have he : i = 1 := by simpa using hi
  subst i
  refine ⟨⟨fun _ _ _ => {()}, fun _ _ _ => by simp, fun _ _ _ _ _ _ => .inl rfl, ?_⟩⟩
  rintro x y ⟨θ, hx, hy⟩
  exact ⟨∅, ∅, le_rfl, θ, by simp, fun a _ => hx a, fun a _ => hy a⟩

theorem no_selected_rows :
    (𝔼 x, if Fits p (fun _ => 1) 1 residual x then (1 : ℝ) else 0) ≤
      (1 : ℝ) ^ 1 * Real.exp (38 * 1 * 1) *
        ∏ i ∈ Icc 1 1, (p i / p (i-1)) ^ (1 - (0 : ℕ)) := by
  exact fit_le_of_cover (le_refl (2 : ℝ)) (le_refl 1) (le_refl 1) (by norm_num)
    (le_refl 1) schedule (by norm_num [p]) (fun _ _ => zero_lt_one)
    (fun _ _ _ _ _ => le_rfl) (by simp) (one_candidate _ _)

theorem target_passes :
    Fits p (fun _ => 1) 1 (Optimlib.AuxiliaryRows.residual 1 10 (fun _ => 1)
      (fun _ (_ : Unit) (_ : Fin 1) => (1 : ℝ)) (fun _ (x : Bool) => if x then 0 else 10))
      (fun _ => true) := by
  apply Target.fits _ (by norm_num) (by decide) (by norm_num)
    (fun _ _ => zero_lt_one) (fun _ _ _ _ _ => le_rfl) (by intro j x; cases x <;> norm_num)
  refine ⟨(), fun _ => 1, ?_, ?_, ?_⟩
  · intro i _ j
    norm_num
  · intro j
    norm_num [Real.inner_apply]
  · intro j h hh
    have hh' : h = 1 := by simpa using hh
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool]
    norm_num [Real.inner_apply, hh', p]

end Optimlib.Examples.RowFit

#print axioms Optimlib.AuxiliaryRows.expect_all
#print axioms Optimlib.AuxiliaryRows.restrictPair
#print axioms Optimlib.AuxiliaryRows.expect_selected
#print axioms Optimlib.AuxiliaryRows.distinct_sample_le
#print axioms Optimlib.AuxiliaryRows.RowTest
#print axioms Optimlib.AuxiliaryRows.RowTest.failure
#print axioms Optimlib.AuxiliaryRows.RowTest.Valid
#print axioms Optimlib.AuxiliaryRows.RowTest.mass
#print axioms Optimlib.AuxiliaryRows.RowTest.value
#print axioms Optimlib.AuxiliaryRows.RowTest.failure_bounds
#print axioms Optimlib.AuxiliaryRows.RowTest.mass_bounds
#print axioms Optimlib.AuxiliaryRows.RowTest.value_nonneg
#print axioms Optimlib.AuxiliaryRows.RowTest.value_le
#print axioms Optimlib.AuxiliaryRows.RowTest.mass_le_value
#print axioms Optimlib.AuxiliaryRows.RowTest.Valid.previous_mass
#print axioms Optimlib.AuxiliaryRows.RowTest.Valid.value_le_capped
#print axioms Optimlib.AuxiliaryRows.factors
#print axioms Optimlib.AuxiliaryRows.transfer
#print axioms Optimlib.AuxiliaryRows.ratio_ge
#print axioms Optimlib.AuxiliaryRows.capped_le
#print axioms Optimlib.AuxiliaryRows.factor_le
#print axioms Optimlib.AuxiliaryRows.telescope
#print axioms Optimlib.AuxiliaryRows.weighted_occurrences
#print axioms Optimlib.AuxiliaryRows.selection_sum_subtype
#print axioms Optimlib.AuxiliaryRows.stage_count_le_pow
#print axioms Optimlib.AuxiliaryRows.resolution_bounds
#print axioms Optimlib.AuxiliaryRows.threshold
#print axioms Optimlib.AuxiliaryRows.mesh
#print axioms Optimlib.AuxiliaryRows.threshold_bounds
#print axioms Optimlib.AuxiliaryRows.mesh_valid
#print axioms Optimlib.AuxiliaryRows.RowTest.Joint
#print axioms Optimlib.AuxiliaryRows.RowTest.Cover
#print axioms Optimlib.AuxiliaryRows.RowTest.value_le_joint
#print axioms Optimlib.AuxiliaryRows.RowTest.Cover.expect_le
#print axioms Optimlib.AuxiliaryRows.RowTest.Covers
#print axioms Optimlib.AuxiliaryRows.RowTest.overhead
#print axioms Optimlib.AuxiliaryRows.RowTest.budget
#print axioms Optimlib.AuxiliaryRows.RowTest.expect_value_le
#print axioms Optimlib.AuxiliaryRows.RowTest.fit_le
#print axioms Optimlib.AuxiliaryRows.Fresh
#print axioms Optimlib.AuxiliaryRows.Fits
#print axioms Optimlib.AuxiliaryRows.Fresh.failure_le
#print axioms Optimlib.AuxiliaryRows.fit_le_of_cover
#print axioms Optimlib.AuxiliaryRows.Domain
#print axioms Optimlib.AuxiliaryRows.residual
#print axioms Optimlib.AuxiliaryRows.Close
#print axioms Optimlib.AuxiliaryRows.Close.domain
#print axioms Optimlib.AuxiliaryRows.residual_step
#print axioms Optimlib.AuxiliaryRows.Target
#print axioms Optimlib.AuxiliaryRows.Target.fits
#print axioms Optimlib.AuxiliaryRows.target_le_of_cover
#print axioms Optimlib.Examples.RowFit.mesh_boundary
#print axioms Optimlib.Examples.RowFit.one_candidate
#print axioms Optimlib.Examples.RowFit.no_selected_rows
#print axioms Optimlib.Examples.RowFit.target_passes
