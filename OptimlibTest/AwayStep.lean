import Optimlib

set_option autoImplicit false

open Optimlib.FrankWolfe
open scoped Classical

namespace Optimlib.Examples.AwayStep

noncomputable def atoms : Fin 2 → ℝ := ![1, 2]

noncomputable def mass : Fin 2 → ℝ := ![3 / 4, 1 / 4]

local notation "Q" => halfSquaredDist (0 : ℝ)
local notation "C" => convexHull ℝ (Set.range atoms)

theorem gradient_Q (x : ℝ) : gradient Q x = x := by
  rw [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero]

theorem quadratic : IsSmoothModel atoms Q 1 1 ∧ StrongConvexOn C 1 Q ∧ 1 ∈ minimizers Q C := by
  have hC : C ⊆ Set.Icc (1 : ℝ) 2 := by
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [atoms]
  refine ⟨⟨zero_lt_one, ?_, fun z _ => (hasGradientAt_halfSquaredDist _ z).differentiableAt, ?_⟩,
    ?_, ?_⟩
  · have hd := Metric.diam_mono hC isCompact_Icc.isBounded
    norm_num [Real.diam_Icc (by norm_num : (1 : ℝ) ≤ 2)] at hd ⊢
    simpa using pow_le_pow_left₀ Metric.diam_nonneg hd 2
  · rw [show gradient Q = id from funext gradient_Q]
    exact LipschitzWith.id.lipschitzOnWith
  · rw [strongConvexOn_iff_convex]
    simpa [halfSquaredDist, div_eq_inv_mul] using convexOn_const (0 : ℝ) (convex_convexHull ℝ (Set.range atoms))
  · rw [mem_minimizers_halfSquaredDist_iff (convex_convexHull ℝ _)]
    refine ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun z hz => ?_⟩
    simpa using sub_nonneg.mpr (hC hz).1

theorem full_fw :
    let a : Fin 2 → ℝ := ![0, 1]
    let b := awayStepWeights atoms Q 1 a 0 1
    1 < frankWolfeGap Q (barycenter atoms a) (atoms 0) ∧ awayMax a 1 = 0 ∧
      awayStepSize atoms Q 1 a 0 1 = 1 ∧ ¬ IsAwayDrop atoms Q 1 a 0 1 ∧
      support b = {0} ∧ barycenter atoms b = 1 ∧
      Q (barycenter atoms b) - Q 1 ≤ 3 / 4 * (Q (barycenter atoms a) - Q 1) := by
  intro a b
  obtain ⟨hm, hc, hp⟩ := quadratic
  have ha : IsWeights a := by norm_num [a, IsWeights, Fin.forall_fin_succ]
  have hs : IsFWAtom atoms (gradient Q (barycenter atoms a)) 0 := by
    norm_num [IsFWAtom, gradient_Q, barycenter, atoms, a, Fin.forall_fin_succ]
  have hv : IsAwayAtom atoms a (gradient Q (barycenter atoms a)) 1 := by
    norm_num [IsAwayAtom, gradient_Q, barycenter, atoms, a, Fin.forall_fin_succ]
  have hd : ¬ IsAwayDrop atoms Q 1 a 0 1 := by
    norm_num [IsAwayDrop, frankWolfeGap, awayGap, gradient_Q, barycenter, atoms, a]
  have hγ : awayStepSize atoms Q 1 a 0 1 = 1 := by
    norm_num [awayStepSize, frankWolfeGap, awayGap, gradient_Q, barycenter, atoms, a]
  have hb : b = fwWeights a 0 1 := by
    unfold b awayStepWeights
    rw [hγ]
    norm_num [frankWolfeGap, awayGap, gradient_Q, barycenter, atoms, a]
  refine ⟨?_, ?_, hγ, hd, by rw [hb, support_fwWeights_full], ?_, ?_⟩
  · norm_num [frankWolfeGap, gradient_Q, barycenter, atoms, a]
  · norm_num [awayMax, a]
  · rw [hb, barycenter_fwWeights]
    norm_num [atoms]
  · have hg : 2 * 1 * (Q (barycenter atoms a) - Q 1) ≤ pairwiseGap atoms Q a 0 1 ^ 2 := by
      rw [pairwiseGap, gradient_Q]
      norm_num [halfSquaredDist, barycenter, atoms, a]
    have h := awayStep_contraction hm (strongConvexOn_zero.mp (hc.mono zero_le_one)) hp ha hs hv hg hd
    convert h using 2
    norm_num

theorem clipped_away :
    let b := awayStepWeights atoms Q 1 mass 0 1
    IsFWAtom atoms (gradient Q (barycenter atoms mass)) 0 ∧
      IsAwayAtom atoms mass (gradient Q (barycenter atoms mass)) 1 ∧
      IsAwayDrop atoms Q 1 mass 0 1 ∧ awayStepSize atoms Q 1 mass 0 1 = 1 / 3 ∧
      awayGap atoms Q mass 1 = 15 / 16 ∧ ¬ IsWeights (awayWeights mass 1 (15 / 16)) ∧
      IsWeights b ∧ support b = {0} ∧ barycenter atoms b = 1 := by
  intro b
  have ha : IsWeights mass := by norm_num [mass, IsWeights, Fin.forall_fin_succ]
  have hs : IsFWAtom atoms (gradient Q (barycenter atoms mass)) 0 := by
    norm_num [IsFWAtom, gradient_Q, barycenter, atoms, mass, Fin.forall_fin_succ]
  have ha' : IsAwayAtom atoms mass (gradient Q (barycenter atoms mass)) 1 := by
    norm_num [IsAwayAtom, gradient_Q, barycenter, atoms, mass, Fin.forall_fin_succ]
  have hd : IsAwayDrop atoms Q 1 mass 0 1 := by
    norm_num [IsAwayDrop, awayMax, frankWolfeGap, awayGap, gradient_Q, barycenter, atoms, mass]
  have hγ : awayStepSize atoms Q 1 mass 0 1 = awayMax mass 1 := by
    simp only [awayStepSize, ite_eq_left hd.1, max_eq_right hd.1.le, min_eq_left hd.2]
  have hb : b = awayWeights mass 1 (awayMax mass 1) := by
    unfold b
    rw [awayStepWeights, ite_eq_left hd.1, hγ]
  have hv : mass 1 < 1 := by norm_num [mass]
  refine ⟨hs, ha', hd, by rw [hγ]; norm_num [awayMax, mass], ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [awayGap, gradient_Q, barycenter, atoms, mass]
  · rw [ha.awayWeights_iff hv (by norm_num)]
    norm_num [awayMax, mass]
  · exact awayStepWeights_preserves atoms Q zero_lt_one ha hs ha'
  · rw [hb, support_awayWeights_drop _ _ hv ha]
    ext i
    fin_cases i <;> norm_num [mass]
  · rw [hb, barycenter_awayWeights]
    norm_num [awayMax, barycenter, atoms, mass]

theorem drop_count_and_total_rate :
    ∃ a s v, a 0 = mass ∧ IsAwayStepOrbit atoms Q 1 a s v ∧ ∃ q ∈ Set.Ioo (0 : ℝ) 1,
      ∀ N : ℕ, 2 * Nat.count (fun k => IsAwayDrop atoms Q 1 (a k) (s k) (v k)) N ≤ N + 1 ∧
        Q (barycenter atoms (a N)) - Q 1 ≤ q ^ ((N - 1) / 2) * (9 / 32) := by
  obtain ⟨hm, hc, hp⟩ := quadratic
  have ha : IsWeights mass := by norm_num [mass, IsWeights, Fin.forall_fin_succ]
  obtain ⟨a, s, v, he, h⟩ := exists_awayStepOrbit atoms Q hm.pos ha
  obtain ⟨μA, _, hq, hr⟩ := h.linear_rate hm zero_lt_one hc hp
  refine ⟨a, s, v, he, h, _, hq, fun N => ?_⟩
  have hcard : (support (a 0)).card = 2 := by
    have hs : support (a 0) = Finset.univ := by
      ext i
      fin_cases i <;> norm_num [he, mass]
    simp [hs]
  constructor
  · have hcount := h.drop_count_le hm.pos N
    have hpos := Finset.card_pos.mpr (h.weights hm.pos N).support_nonempty
    dsimp only at hcount
    omega
  · have hzero : Q (barycenter atoms (a 0)) - Q 1 = 9 / 32 := by
      norm_num [he, halfSquaredDist, barycenter, atoms, mass]
    specialize hr N
    rwa [hcard, show N + 1 - 2 = N - 1 by omega, hzero] at hr

end Optimlib.Examples.AwayStep

#print axioms Optimlib.FrankWolfe.IsFWAtom.isLinearMinOracle
#print axioms Optimlib.FrankWolfe.pairwiseGap
#print axioms Optimlib.FrankWolfe.IsSmoothModel
#print axioms Optimlib.FrankWolfe.IsSmoothModel.decrease
#print axioms Optimlib.FrankWolfe.contraction_of_decrease
#print axioms Optimlib.FrankWolfe.IsAtomOrbit
#print axioms Optimlib.FrankWolfe.PreservesWeights
#print axioms Optimlib.FrankWolfe.IsAtomOrbit.isWeights
#print axioms Optimlib.FrankWolfe.exists_atomOrbit
#print axioms Optimlib.FrankWolfe.awayGap
#print axioms Optimlib.FrankWolfe.awayStepSize
#print axioms Optimlib.FrankWolfe.IsAwayDrop
#print axioms Optimlib.FrankWolfe.awayStepWeights
#print axioms Optimlib.FrankWolfe.awayStepSize_nonneg
#print axioms Optimlib.FrankWolfe.awayStepWeights_preserves
#print axioms Optimlib.FrankWolfe.awayStep_decrease
#print axioms Optimlib.FrankWolfe.awayStep_contraction
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit
#print axioms Optimlib.FrankWolfe.exists_awayStepOrbit
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.weights
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.support_drop
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.support_card_le
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.drop_count_le
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.objective_le
#print axioms Optimlib.FrankWolfe.IsAwayStepOrbit.linear_rate
#print axioms Optimlib.Examples.AwayStep.atoms
#print axioms Optimlib.Examples.AwayStep.mass
#print axioms Optimlib.Examples.AwayStep.gradient_Q
#print axioms Optimlib.Examples.AwayStep.quadratic
#print axioms Optimlib.Examples.AwayStep.full_fw
#print axioms Optimlib.Examples.AwayStep.clipped_away
#print axioms Optimlib.Examples.AwayStep.drop_count_and_total_rate
