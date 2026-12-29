import Optimlib

set_option autoImplicit false

open Optimlib.FrankWolfe

namespace Optimlib.Examples.FrankWolfeVariants

noncomputable def mass : Fin 3 → ℝ := ![0, 1 / 3, 2 / 3]

noncomputable def atoms : Fin 3 → ℝ := ![0, 2, 1]

theorem weights : IsWeights mass := by
  norm_num [IsWeights, mass, Fin.forall_fin_succ, Fin.sum_univ_three]

theorem active : support mass = {1, 2} := by
  ext i
  fin_cases i <;> norm_num [mass]

theorem extrema : IsFWAtom atoms 1 0 ∧ IsAwayAtom atoms mass 1 1 := by
  norm_num [IsFWAtom, IsAwayAtom, atoms, mass, Real.inner_apply, Fin.forall_fin_succ]

theorem zero_weight_not_away :
    let A : Fin 3 → ℝ := ![5, 2, 1]
    IsAwayAtom A mass 1 1 ∧ ¬ IsAwayAtom A mass 1 0 ∧ 0 ∉ support mass := by
  norm_num [IsAwayAtom, mass, Real.inner_apply, Fin.forall_fin_succ]

theorem partial_fw :
    IsWeights (fwWeights mass 0 (1 / 4)) ∧ barycenter atoms (fwWeights mass 0 (1 / 4)) = 1 := by
  refine ⟨weights.fwWeights _ (by norm_num) (by norm_num), ?_⟩
  rw [barycenter_fwWeights]
  norm_num [barycenter, atoms, mass, Fin.sum_univ_three]

theorem singleton_away_disabled :
    let a := fwWeights mass 0 1
    IsWeights a ∧ support a = {0} ∧ IsAwayAtom atoms a 1 0 ∧ awayMax a 0 = 0 ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧ γ ≤ awayMax a 0 := by
  intro a
  have ha : IsWeights a := weights.fwWeights _ zero_le_one le_rfl
  have hs : support a = {0} := support_fwWeights_full _ _
  have hm := ha.awayMax_eq_zero_of_singleton hs
  refine ⟨ha, hs, ?_, hm, ?_⟩
  · norm_num [IsAwayAtom, a, fwWeights, Fin.forall_fin_succ]
  · rintro ⟨γ, hγ, hle⟩
    exact hγ.not_ge (hle.trans_eq hm)

theorem away_drop :
    awayMax mass 1 = 1 / 2 ∧ IsWeights (awayWeights mass 1 (1 / 2)) ∧
      support (awayWeights mass 1 (1 / 2)) = {2} ∧
      barycenter atoms (awayWeights mass 1 (1 / 2)) = 1 ∧
      ¬ IsWeights (awayWeights mass 1 (3 / 5)) := by
  have hm : awayMax mass 1 = 1 / 2 := by norm_num [awayMax, mass]
  have hv : mass 1 < 1 := by norm_num [mass]
  refine ⟨hm, weights.awayWeights hv (by norm_num) hm.ge, ?_, ?_, ?_⟩
  · rw [← hm, support_awayWeights_drop _ _ hv weights, active]
    decide
  · rw [barycenter_awayWeights]
    norm_num [barycenter, atoms, mass, Fin.sum_univ_three]
  · rw [weights.awayWeights_iff hv (by norm_num), hm]
    norm_num

theorem pairwise_swap :
    let b := pairwiseWeights mass 0 1 (mass 1)
    IsWeights b ∧ support b = {0, 2} ∧ (support b).card = (support mass).card ∧
      barycenter atoms b = 2 / 3 ∧ ¬ IsWeights (pairwiseWeights mass 0 1 (1 / 2)) := by
  intro b
  have hs : support b = {0, 2} := by
    unfold b
    rw [weights.support_pairwiseWeights_transfer 0 (by norm_num [mass]), active]
    decide
  refine ⟨weights.pairwiseWeights _ (weights.1 _) le_rfl, hs, ?_, ?_, ?_⟩
  · rw [hs, active]
    decide
  · unfold b
    rw [barycenter_pairwiseWeights]
    norm_num [barycenter, atoms, mass, Fin.sum_univ_three]
  · rw [weights.pairwiseWeights_iff (by decide) (by norm_num)]
    norm_num [mass]

theorem repeated_atoms_and_ties :
    let A : Fin 3 → ℝ := ![5, 1, 1]
    let b := pairwiseWeights mass 2 1 (mass 1)
    IsFWAtom A 1 1 ∧ IsFWAtom A 1 2 ∧ IsAwayAtom A mass 1 1 ∧ IsAwayAtom A mass 1 2 ∧
      IsWeights b ∧ support b = {2} ∧ barycenter A b = barycenter A mass := by
  intro A b
  have h : IsFWAtom A 1 1 ∧ IsFWAtom A 1 2 ∧
      IsAwayAtom A mass 1 1 ∧ IsAwayAtom A mass 1 2 := by
    norm_num [A, IsFWAtom, IsAwayAtom, mass, Real.inner_apply, Fin.forall_fin_succ]
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, weights.pairwiseWeights _ (weights.1 _) le_rfl, ?_, ?_⟩
  · unfold b
    rw [weights.support_pairwiseWeights_transfer 2 (by norm_num [mass]), active]
    decide
  · unfold b
    rw [barycenter_pairwiseWeights]
    simp [A]

end Optimlib.Examples.FrankWolfeVariants

#print axioms Optimlib.FrankWolfe.IsWeights
#print axioms Optimlib.FrankWolfe.barycenter
#print axioms Optimlib.FrankWolfe.support
#print axioms Optimlib.FrankWolfe.IsFWAtom
#print axioms Optimlib.FrankWolfe.IsAwayAtom
#print axioms Optimlib.FrankWolfe.awayMax
#print axioms Optimlib.FrankWolfe.mem_support
#print axioms Optimlib.FrankWolfe.IsWeights.support_nonempty
#print axioms Optimlib.FrankWolfe.IsWeights.le_one
#print axioms Optimlib.FrankWolfe.IsWeights.barycenter_mem
#print axioms Optimlib.FrankWolfe.mem_convexHull_iff_exists_weights
#print axioms Optimlib.FrankWolfe.exists_fwAtom
#print axioms Optimlib.FrankWolfe.IsWeights.exists_awayAtom
#print axioms Optimlib.FrankWolfe.inner_barycenter
#print axioms Optimlib.FrankWolfe.IsFWAtom.le_barycenter
#print axioms Optimlib.FrankWolfe.IsFWAtom.le_of_mem
#print axioms Optimlib.FrankWolfe.IsAwayAtom.barycenter_le
#print axioms Optimlib.FrankWolfe.IsWeights.awayMax_nonneg
#print axioms Optimlib.FrankWolfe.IsWeights.eq_one_iff_support_eq_singleton
#print axioms Optimlib.FrankWolfe.IsWeights.awayMax_pos_iff
#print axioms Optimlib.FrankWolfe.IsWeights.awayMax_eq_zero_of_singleton
#print axioms Optimlib.FrankWolfe.fwWeights
#print axioms Optimlib.FrankWolfe.awayWeights
#print axioms Optimlib.FrankWolfe.pairwiseWeights
#print axioms Optimlib.FrankWolfe.IsWeights.fwWeights
#print axioms Optimlib.FrankWolfe.IsWeights.awayWeights
#print axioms Optimlib.FrankWolfe.IsWeights.pairwiseWeights
#print axioms Optimlib.FrankWolfe.IsWeights.awayWeights_iff
#print axioms Optimlib.FrankWolfe.IsWeights.pairwiseWeights_iff
#print axioms Optimlib.FrankWolfe.barycenter_fwWeights
#print axioms Optimlib.FrankWolfe.barycenter_awayWeights
#print axioms Optimlib.FrankWolfe.barycenter_pairwiseWeights
#print axioms Optimlib.FrankWolfe.support_fwWeights_subset
#print axioms Optimlib.FrankWolfe.support_awayWeights_subset
#print axioms Optimlib.FrankWolfe.support_awayWeights_drop
#print axioms Optimlib.FrankWolfe.support_fwWeights_full
#print axioms Optimlib.FrankWolfe.IsWeights.support_pairwiseWeights_transfer
#print axioms Optimlib.Examples.FrankWolfeVariants.mass
#print axioms Optimlib.Examples.FrankWolfeVariants.atoms
#print axioms Optimlib.Examples.FrankWolfeVariants.weights
#print axioms Optimlib.Examples.FrankWolfeVariants.active
#print axioms Optimlib.Examples.FrankWolfeVariants.extrema
#print axioms Optimlib.Examples.FrankWolfeVariants.zero_weight_not_away
#print axioms Optimlib.Examples.FrankWolfeVariants.partial_fw
#print axioms Optimlib.Examples.FrankWolfeVariants.singleton_away_disabled
#print axioms Optimlib.Examples.FrankWolfeVariants.away_drop
#print axioms Optimlib.Examples.FrankWolfeVariants.pairwise_swap
#print axioms Optimlib.Examples.FrankWolfeVariants.repeated_atoms_and_ties
