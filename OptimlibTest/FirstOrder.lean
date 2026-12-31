/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

open NLP

private def noEqualities : Empty → ℝ → ℝ := Empty.elim

private def squareConstraint : Unit → ℝ → ℝ := fun _ x => x ^ 2

private theorem squareConstraint_gradient (i : Unit) : gradient (squareConstraint i) 0 = 0 := by
  rw [gradient_eq_deriv']
  change deriv (fun x : ℝ => x ^ 2) 0 = 0
  simp

private theorem squareConstraint_min : IsMinOn id (feasibleSet squareConstraint noEqualities) 0 := by
  intro x hx
  have he : x ^ 2 = 0 := le_antisymm (hx.1 ()) (sq_nonneg x)
  exact (sq_eq_zero_iff.mp he).ge

theorem squareConstraint_linearization_strict :
    posTangentConeAt (feasibleSet squareConstraint noEqualities) 0 ⊂
      linearizedCone squareConstraint noEqualities 0 := by
  have hx : (0 : ℝ) ∈ feasibleSet squareConstraint noEqualities :=
    ⟨fun _ => by simp [squareConstraint], fun j => j.elim⟩
  have hg (i : Unit) : DifferentiableAt ℝ (squareConstraint i) 0 :=
    (hasDerivAt_pow 2 0).differentiableAt
  refine (Set.ssubset_iff_of_subset (posTangentConeAt_subset_linearizedCone hx hg
    (fun j => j.elim))).mpr ⟨-1, ?_, ?_⟩
  · exact ⟨fun i _ => by rw [squareConstraint_gradient, inner_zero_left], fun j => j.elim⟩
  · intro ht
    have hn := squareConstraint_min.isLocalMinOn.hasFDerivWithinAt_nonneg
      (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).hasFDerivWithinAt ht
    exact not_le_of_gt neg_one_lt_zero hn

theorem squareConstraint_no_kkt :
    (0 : ℝ) ∈ feasibleSet squareConstraint noEqualities ∧
    IsMinOn id (feasibleSet squareConstraint noEqualities) 0 ∧
    ¬ MFCQ squareConstraint noEqualities 0 ∧
    ¬ ∃ μ ν, KKT id squareConstraint noEqualities 0 μ ν := by
  refine ⟨⟨fun _ => by simp [squareConstraint], fun j => j.elim⟩, squareConstraint_min, ?_, ?_⟩
  · rintro ⟨_, d, hd, _⟩
    have hn := hd () (show squareConstraint () 0 = 0 by simp [squareConstraint])
    simp [squareConstraint_gradient] at hn
  · rintro ⟨μ, ν, hk⟩
    have he := hk.stationarity
    simp only [squareConstraint_gradient, smul_zero, Finset.sum_const_zero, Fintype.sum_empty,
      add_zero] at he
    simp [gradient_eq_deriv'] at he

theorem squareConstraint_abnormal_akkt :
    AKKT id squareConstraint noEqualities 0 ∧
      (∃ μ ν, FritzJohn id squareConstraint noEqualities 0 0 μ ν) ∧
      ¬ GCQ squareConstraint noEqualities 0 ∧
      ¬ ∃ μ ν, KKT id squareConstraint noEqualities 0 μ ν := by
  obtain ⟨hx, hm, hn, hk⟩ := squareConstraint_no_kkt
  exact ⟨akkt_of_localMin hx hm.isLocalMinOn contDiffAt_id (fun _ => contDiffAt_id.pow 2)
    (fun j => j.elim), not_not.mp (mt (mfcq_iff_no_abnormal hx id).mpr hn),
    fun hq => hk (hq.exists_kkt hx hm.isLocalMinOn differentiableAt_id), hk⟩

private def duplicateConstraints : Bool → ℝ → ℝ := fun _ => id

theorem duplicateConstraints_mfcq : MFCQ duplicateConstraints noEqualities 0 := by
  refine ⟨fun b => ⟨0, funext fun j => j.elim⟩, -1, fun i _ => ?_, fun j => j.elim⟩
  simp [duplicateConstraints, gradient_eq_deriv']

theorem duplicateConstraints_tangent :
    posTangentConeAt (feasibleSet duplicateConstraints noEqualities) 0 =
      linearizedCone duplicateConstraints noEqualities 0 :=
  duplicateConstraints_mfcq.posTangentConeAt_eq_linearizedCone
    ⟨fun _ => le_rfl, fun j => j.elim⟩ (fun _ => differentiableAt_id) (fun j => j.elim)

theorem duplicateConstraints_exists_kkt :
    ∃ μ ν, KKT Neg.neg duplicateConstraints noEqualities 0 μ ν := by
  have hm : IsMinOn Neg.neg (feasibleSet duplicateConstraints noEqualities) 0 :=
    fun _ hx => neg_le_neg (hx.1 true)
  exact duplicateConstraints_mfcq.exists_kkt ⟨fun _ => le_rfl, fun j => j.elim⟩
    hm.isLocalMinOn (hasDerivAt_neg 0).differentiableAt (fun _ => differentiableAt_id)
    (fun j => j.elim)

theorem duplicateConstraints_nonunique :
    ¬ LICQ duplicateConstraints noEqualities 0 ∧
      ∃ μ μ' ν, KKT Neg.neg duplicateConstraints noEqualities 0 μ ν ∧
        KKT Neg.neg duplicateConstraints noEqualities 0 μ' ν ∧ μ ≠ μ' := by
  let μ := fun b i : Bool => if i = b then (1 : ℝ) else 0
  have hk (b : Bool) : KKT Neg.neg duplicateConstraints noEqualities 0 (μ b) 0 := by
    refine ⟨⟨fun _ => le_rfl, fun j => j.elim⟩, fun _ => ite_nonneg zero_le_one le_rfl,
      fun _ => mul_zero _, ?_⟩
    cases b <;> simp [μ, duplicateConstraints, gradient_eq_deriv']
  have hne : μ true ≠ μ false := fun h => one_ne_zero (congr_fun h true)
  exact ⟨fun hq => hne (hq.kkt_unique (hk true) (hk false)).1,
    μ true, μ false, 0, hk true, hk false, hne⟩

theorem duplicateConstraints_curvature :
    let M := multiplierSet Neg.neg duplicateConstraints noEqualities 0
    IsCompact M ∧ ∃ p ∈ M, 0 ≤ lagrangianHessian Neg.neg duplicateConstraints noEqualities 0
      p.1 p.2 0 ∧ IsMaxOn (fun q => lagrangianHessian Neg.neg duplicateConstraints
        noEqualities 0 q.1 q.2 0) M p := by
  intro M
  have hm : IsMinOn Neg.neg (feasibleSet duplicateConstraints noEqualities) 0 :=
    fun _ hx => neg_le_neg (hx.1 true)
  exact ⟨duplicateConstraints_mfcq.isCompact_multiplierSet _,
    duplicateConstraints_mfcq.exists_max_lagrangianHessian_nonneg
      ⟨fun _ => le_rfl, fun j => j.elim⟩ hm.isLocalMinOn contDiffAt_id.neg
      (fun _ => contDiffAt_id) (fun j => j.elim)
      ⟨⟨fun _ _ => by simp, fun j => j.elim⟩, by simp⟩⟩

theorem singleEquality_unique_kkt :
    let g : Empty → ℝ → ℝ := Empty.elim
    let h : Unit → ℝ → ℝ := fun _ => id
    ∃! p : (Empty → ℝ) × (Unit → ℝ), KKT id g h 0 p.1 p.2 := by
  intro g h
  have hq : LICQ g h 0 := by
    apply LinearIndependent.of_subsingleton (.inr ())
    change gradient (id : ℝ → ℝ) 0 ≠ 0
    simp [gradient_eq_deriv']
  have hm : IsMinOn id (feasibleSet g h) 0 := fun _ hx => (hx.2 ()).ge
  exact hq.existsUnique_kkt ⟨fun i => i.elim, fun _ => rfl⟩ hm.isLocalMinOn
    differentiableAt_id (fun i => i.elim) (fun _ => contDiffAt_id)

end Optimlib.Examples

#print axioms Optimlib.NLP.feasibleSet
#print axioms Optimlib.NLP.activeSet
#print axioms Optimlib.NLP.linearizedCone
#print axioms Optimlib.NLP.LICQ
#print axioms Optimlib.NLP.MFCQ
#print axioms Optimlib.NLP.KKT
#print axioms Optimlib.NLP.LICQ.exists_direction
#print axioms Optimlib.NLP.LICQ.mfcq
#print axioms Optimlib.NLP.posTangentConeAt_subset_linearizedCone
#print axioms Optimlib.NLP.MFCQ.posTangentConeAt_eq_linearizedCone
#print axioms Optimlib.NLP.exists_kkt_of_linearizedCone
#print axioms Optimlib.NLP.MFCQ.exists_kkt
#print axioms Optimlib.NLP.KKT.eq_zero_of_not_active
#print axioms Optimlib.NLP.LICQ.kkt_unique
#print axioms Optimlib.NLP.LICQ.existsUnique_kkt
#print axioms Optimlib.Examples.squareConstraint_linearization_strict
#print axioms Optimlib.Examples.squareConstraint_no_kkt
#print axioms Optimlib.Examples.squareConstraint_abnormal_akkt
#print axioms Optimlib.Examples.duplicateConstraints_curvature
#print axioms Optimlib.Examples.duplicateConstraints_mfcq
#print axioms Optimlib.Examples.duplicateConstraints_tangent
#print axioms Optimlib.Examples.duplicateConstraints_exists_kkt
#print axioms Optimlib.Examples.duplicateConstraints_nonunique
#print axioms Optimlib.Examples.singleEquality_unique_kkt
