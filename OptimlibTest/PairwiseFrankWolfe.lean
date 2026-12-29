import Optimlib

set_option autoImplicit false

open Optimlib.FrankWolfe

namespace Optimlib.Examples.PairwiseFrankWolfe

noncomputable def atoms : Fin 3 → ℝ := ![3, 5, 4]

noncomputable def mass : ℕ → Fin 3 → ℝ
  | 0 => ![0, 1 / 3, 2 / 3]
  | 1 => ![1 / 3, 0, 2 / 3]
  | _ + 2 => ![1, 0, 0]

def awayAt : ℕ → Fin 3
  | 0 => 1
  | 1 => 2
  | _ + 2 => 0

local notation "Q" => halfSquaredDist (0 : ℝ)
local notation "C" => convexHull ℝ (Set.range atoms)

theorem gradient_Q (x : ℝ) : gradient Q x = x := by
  rw [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero]

theorem quadratic : IsSmoothModel atoms Q 1 4 ∧ StrongConvexOn C 1 Q ∧ 3 ∈ minimizers Q C := by
  have hC : C ⊆ Set.Icc (3 : ℝ) 5 := by
    refine convexHull_min ?_ (convex_Icc _ _)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> norm_num [atoms]
  refine ⟨⟨by norm_num, ?_, fun z _ => (hasGradientAt_halfSquaredDist _ z).differentiableAt, ?_⟩,
    ?_, ?_⟩
  · have hd := Metric.diam_mono hC isCompact_Icc.isBounded
    norm_num [Real.diam_Icc (by norm_num : (3 : ℝ) ≤ 5)] at hd ⊢
    exact (pow_le_pow_left₀ Metric.diam_nonneg hd 2).trans (by norm_num)
  · rw [show gradient Q = id from funext gradient_Q]
    exact LipschitzWith.id.lipschitzOnWith
  · rw [strongConvexOn_iff_convex]
    simpa [halfSquaredDist, div_eq_inv_mul] using convexOn_const (0 : ℝ) (convex_convexHull ℝ (Set.range atoms))
  · rw [mem_minimizers_halfSquaredDist_iff (convex_convexHull ℝ _)]
    refine ⟨subset_convexHull ℝ _ ⟨0, rfl⟩, fun z hz => ?_⟩
    rw [Real.inner_apply, sub_zero]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (hC hz).1)

theorem gains (k : ℕ) : pairwiseGap atoms Q (mass k) 0 (awayAt k) =
    if k = 0 then 26 / 3 else if k = 1 then 11 / 3 else 0 := by
  rcases k with _ | _ | k <;>
    norm_num [pairwiseGap, gradient_Q, barycenter, atoms, mass, awayAt, Fin.sum_univ_three]

theorem orbit : IsPairwiseOrbit atoms Q 4 mass (fun _ => 0) awayAt := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [IsWeights, mass, Fin.forall_fin_succ, Fin.sum_univ_three]
  · rintro (_ | _ | k) <;>
      norm_num [IsFWAtom, gradient_Q, barycenter, atoms, mass, Fin.sum_univ_three, Fin.forall_fin_succ]
  · rintro (_ | _ | k) <;>
      norm_num [IsAwayAtom, gradient_Q, barycenter, atoms, mass, awayAt, Fin.sum_univ_three,
        Fin.forall_fin_succ]
  · intro k
    rw [pairwiseStepWeights, pairwiseStepSize, gains]
    funext i
    rcases k with _ | _ | k <;> fin_cases i <;> norm_num [pairwiseWeights, mass, awayAt]

theorem transfer_iff (k : ℕ) : IsPairwiseTransfer atoms Q 4 (mass k) 0 (awayAt k) ↔ k < 2 := by
  rw [IsPairwiseTransfer, gains]
  rcases k with _ | _ | k <;> norm_num [mass, awayAt]

theorem swap_not_a_drop :
    IsPairwiseTransfer atoms Q 4 (mass 0) 0 1 ∧ Q (barycenter atoms (mass 1)) < Q (barycenter atoms (mass 0)) ∧
      support (mass 0) = {1, 2} ∧ support (mass 1) = {0, 2} ∧
      (support (mass 1)).card = (support (mass 0)).card ∧
      ¬ 1 + (support (mass 1)).card ≤ (support (mass 0)).card := by
  have ht := (transfer_iff 0).mpr (by decide)
  have h₀ : support (mass 0) = {1, 2} := by
    ext i
    fin_cases i <;> norm_num [mass]
  have h₁ : support (mass 1) = {0, 2} := by
    ext i
    fin_cases i <;> norm_num [mass]
  exact ⟨ht, orbit.strict_decrease_of_transfer quadratic.1 ht, h₀, h₁,
    by rw [h₀, h₁]; decide, by rw [h₀, h₁]; decide⟩

theorem merge_after_swap :
    IsPairwiseTransfer atoms Q 4 (mass 1) 0 2 ∧ support (mass 2) = {0} ∧
      (∃ σ, mass 2 = redistribute (mass 0) σ) ∧ ¬ IsPairwiseTransfer atoms Q 4 (mass 2) 0 0 := by
  refine ⟨(transfer_iff 1).mpr (by decide), ?_, ?_, (transfer_iff 2).not.mpr (by decide)⟩
  · ext i
    fin_cases i <;> norm_num [mass]
  · exact orbit.redistribution_of_transfers (k := 0) (n := 2) fun i hi =>
      (transfer_iff _).mpr (by omega)

theorem transfer_cap {k n : ℕ}
    (ht : ∀ i < n, IsPairwiseTransfer atoms Q 4 (mass (k + i)) 0 (awayAt (k + i))) : n < 27 := by
  simpa using orbit.transfer_count_lt quadratic.1 ht

theorem normal_step :
    let b := pairwiseStepWeights atoms Q 32 (mass 0) 0 1
    ¬ IsPairwiseTransfer atoms Q 32 (mass 0) 0 1 ∧ pairwiseStepSize atoms Q 32 (mass 0) 0 1 = 13 / 48 ∧
      Q (barycenter atoms b) - Q 3 ≤ 31 / 32 * (Q (barycenter atoms (mass 0)) - Q 3) := by
  intro b
  obtain ⟨hm, _, hp⟩ := quadratic
  have hm' : IsSmoothModel atoms Q 1 32 :=
    { hm with pos := by norm_num, bound := hm.bound.trans (by norm_num) }
  have he : pairwiseGap atoms Q (mass 0) 0 1 = 26 / 3 := by simpa [awayAt] using gains 0
  have hn : ¬ IsPairwiseTransfer atoms Q 32 (mass 0) 0 1 := by
    rw [IsPairwiseTransfer, he]
    norm_num [mass]
  refine ⟨hn, ?_, ?_⟩
  · rw [pairwiseStepSize, he]
    norm_num [mass]
  · have hg : 2 * 1 * (Q (barycenter atoms (mass 0)) - Q 3) ≤
        pairwiseGap atoms Q (mass 0) 0 1 ^ 2 := by
      rw [he]
      norm_num [halfSquaredDist, barycenter, mass, atoms, Fin.sum_univ_three]
    have h := pairwiseStep_contraction hm' hp orbit.initial (orbit.fw 0) (orbit.away 0) hg hn
    rw [show (31 : ℝ) / 32 = 1 - min (1 / 2) (1 / 32) by norm_num]
    exact h

theorem total_rate :
    ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ N : ℕ,
      Q (barycenter atoms (mass N)) - Q 3 ≤ q ^ (N / 27) * (44 / 9) := by
  obtain ⟨hm, hc, hp⟩ := quadratic
  obtain ⟨μA, _, hq, hr⟩ := orbit.linear_rate hm zero_lt_one hc hp
  have hzero : Q (barycenter atoms (mass 0)) - Q 3 = 44 / 9 := by
    norm_num [halfSquaredDist, barycenter, atoms, mass, Fin.sum_univ_three]
  refine ⟨_, hq, fun N => ?_⟩
  simpa only [Fintype.card_fin, show (3 : ℕ) ^ 3 = 27 by decide, hzero] using hr N

end Optimlib.Examples.PairwiseFrankWolfe

#print axioms Optimlib.FrankWolfe.redistribute
#print axioms Optimlib.FrankWolfe.redistribute_id
#print axioms Optimlib.FrankWolfe.redistribute_transfer
#print axioms Optimlib.FrankWolfe.pairwiseStepSize
#print axioms Optimlib.FrankWolfe.pairwiseStepWeights
#print axioms Optimlib.FrankWolfe.IsPairwiseTransfer
#print axioms Optimlib.FrankWolfe.pairwiseGap_nonneg
#print axioms Optimlib.FrankWolfe.pairwiseStepSize_nonneg
#print axioms Optimlib.FrankWolfe.pairwiseStepWeights_preserves
#print axioms Optimlib.FrankWolfe.pairwiseStep_decrease
#print axioms Optimlib.FrankWolfe.pairwiseStep_contraction
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit
#print axioms Optimlib.FrankWolfe.exists_pairwiseOrbit
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.weights
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.antitone
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.strict_decrease_of_transfer
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.redistribution_of_transfers
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.transfer_count_lt
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.exists_normal_step
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.objective_le
#print axioms Optimlib.FrankWolfe.IsPairwiseOrbit.linear_rate
#print axioms Optimlib.Examples.PairwiseFrankWolfe.atoms
#print axioms Optimlib.Examples.PairwiseFrankWolfe.mass
#print axioms Optimlib.Examples.PairwiseFrankWolfe.awayAt
#print axioms Optimlib.Examples.PairwiseFrankWolfe.gradient_Q
#print axioms Optimlib.Examples.PairwiseFrankWolfe.quadratic
#print axioms Optimlib.Examples.PairwiseFrankWolfe.gains
#print axioms Optimlib.Examples.PairwiseFrankWolfe.orbit
#print axioms Optimlib.Examples.PairwiseFrankWolfe.transfer_iff
#print axioms Optimlib.Examples.PairwiseFrankWolfe.swap_not_a_drop
#print axioms Optimlib.Examples.PairwiseFrankWolfe.merge_after_swap
#print axioms Optimlib.Examples.PairwiseFrankWolfe.transfer_cap
#print axioms Optimlib.Examples.PairwiseFrankWolfe.normal_step
#print axioms Optimlib.Examples.PairwiseFrankWolfe.total_rate
