/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- The zero contribution is continuous even though the logarithm itself is not. -/
theorem entropy_zero_coordinate :
    (0 : ℝ) * Real.log 0 = 0 ∧ ContinuousAt (fun x : ℝ => x * Real.log x) 0 ∧
      ¬ ContinuousAt Real.log 0 := by
  exact ⟨zero_mul _, Real.continuous_mul_log.continuousAt,
    fun h => Real.continuousAt_log_iff.mp h rfl⟩

/-- A point mass has strictly positive relative entropy against a fair coin. -/
theorem entropy_point_mass_gap :
    let p : V := !₂[1, 0]
    let q : V := !₂[1 / 2, 1 / 2]
    simplexNegEntropy p = 0 ∧ 0 < relativeEntropy p q := by
  intro p q
  have hp : p ∈ probabilitySimplex (Fin 2) := by
    rw [mem_probabilitySimplex_iff_mem_mixedStrategies]
    norm_num [p, mixedStrategies, Fin.sum_univ_two, Fin.forall_fin_two]
  have hq : q ∈ probabilitySimplex (Fin 2) := by
    norm_num [q, mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  have hpos : ∀ i, 0 < q i := by norm_num [q, Fin.forall_fin_two]
  constructor
  · rw [simplexNegEntropy_of_mem hp]
    simp [negEntropy, p, Fin.sum_univ_two]
  · refine lt_of_le_of_ne (relativeEntropy_nonneg hp hq hpos) fun h => ?_
    have he := (relativeEntropy_eq_zero_iff hp hq hpos).mp h.symm
    have := congrArg (fun r : V => r 1) he
    norm_num [p, q] at this

/-- Zero features impose no extra constraint. The uniform distribution is the
unique maximizer of entropy and the minimum of negative entropy is `-log 2`. -/
theorem maximumEntropy_uniform :
    minimizers negEntropy (probabilitySimplex (Fin 2)) = {(!₂[1 / 2, 1 / 2] : V)} ∧
    optimalValue negEntropy (probabilitySimplex (Fin 2)) = (↑(-Real.log 2) : EReal) := by
  let a : Fin 2 → ℝ := fun _ => 0
  have hm : ∑ i, softmax (momentScores a 0) i • a i = 0 := by simp [a]
  have hs : momentSimplex a 0 = probabilitySimplex (Fin 2) := by
    ext p
    simp [momentSimplex, a]
  have hp : softmax (momentScores a 0) = (!₂[1 / 2, 1 / 2] : V) := by
    apply PiLp.ext
    norm_num [softmax, momentScores, Fin.sum_univ_two, Fin.forall_fin_two]
  have hl : logSumExp (momentScores a 0) = Real.log 2 := by
    norm_num [logSumExp, momentScores, Fin.sum_univ_two]
  rw [← hs, (maximumEntropy_certificate a 0 0 hm).1, optimalValue_negEntropy a 0 0 hm,
    hp, hl, inner_zero_left, zero_sub]
  exact ⟨rfl, rfl⟩

/-- Nonzero multiplier and nonuniform probabilities: the mean of `(0,1)` is `2/3`. -/
theorem maximumEntropy_bernoulli :
    minimizers negEntropy (momentSimplex ![0, 1] (2 / 3 : ℝ)) = {(!₂[1 / 3, 2 / 3] : V)} ∧
    negEntropy (!₂[1 / 3, 2 / 3] : V) = Real.log 2 * (2 / 3) - Real.log 3 := by
  let a : Fin 2 → ℝ := ![0, 1]
  have hlog := Real.exp_log (show (0 : ℝ) < 2 by norm_num)
  have hp : softmax (momentScores a (Real.log 2)) = (!₂[1 / 3, 2 / 3] : V) := by
    apply PiLp.ext
    norm_num [a, softmax, momentScores, Fin.sum_univ_two, Fin.forall_fin_two,
      Real.inner_apply, hlog]
  have hl : logSumExp (momentScores a (Real.log 2)) = Real.log 3 := by
    norm_num [a, logSumExp, momentScores, Fin.sum_univ_two, Real.inner_apply, hlog]
  have hm : ∑ i, softmax (momentScores a (Real.log 2)) i • a i = 2 / 3 := by
    rw [hp]
    norm_num [a, Fin.sum_univ_two]
  have h := maximumEntropy_certificate a _ (Real.log 2) hm
  rw [hp, hl, Real.inner_apply] at h
  exact h

/-- A feasible boundary moment can force a point mass, which no finite softmax gives. -/
theorem maximumEntropy_boundary :
    momentSimplex ![0, 1] (0 : ℝ) = {(!₂[1, 0] : V)} ∧
      ¬ ∃ x : V, softmax x ∈ momentSimplex ![0, 1] (0 : ℝ) := by
  have hs : momentSimplex ![0, 1] (0 : ℝ) = {(!₂[1, 0] : V)} := by
    ext p
    rw [Set.mem_singleton_iff]
    constructor
    · intro hp
      have hsum := hp.1.2
      have hm := hp.2
      norm_num [Fin.sum_univ_two] at hm hsum
      apply PiLp.ext
      norm_num [Fin.forall_fin_two, hm] at hsum ⊢
      exact hsum
    · rintro rfl
      norm_num [momentSimplex, mem_probabilitySimplex, Fin.forall_fin_two, Fin.sum_univ_two]
  refine ⟨hs, ?_⟩
  rintro ⟨x, hx⟩
  rw [hs, Set.mem_singleton_iff] at hx
  have h := softmax_pos x 1
  rw [hx] at h
  exact lt_irrefl (0 : ℝ) h

end Optimlib.Examples

#print axioms Optimlib.probabilitySimplex
#print axioms Optimlib.mem_probabilitySimplex
#print axioms Optimlib.convex_probabilitySimplex
#print axioms Optimlib.isClosed_probabilitySimplex
#print axioms Optimlib.probabilitySimplex_nonempty
#print axioms Optimlib.negEntropy
#print axioms Optimlib.continuous_negEntropy
#print axioms Optimlib.convexOn_negEntropy
#print axioms Optimlib.simplexNegEntropy
#print axioms Optimlib.simplexNegEntropy_of_mem
#print axioms Optimlib.simplexNegEntropy_of_notMem
#print axioms Optimlib.isProperFunction_simplexNegEntropy
#print axioms Optimlib.convex_realEpigraph_simplexNegEntropy
#print axioms Optimlib.lowerSemicontinuous_simplexNegEntropy
#print axioms Optimlib.relativeEntropy
#print axioms Optimlib.relativeEntropy_nonneg
#print axioms Optimlib.relativeEntropy_eq_zero_iff
#print axioms Optimlib.mem_probabilitySimplex_iff_mem_mixedStrategies
#print axioms Optimlib.momentSimplex
#print axioms Optimlib.momentScores
#print axioms Optimlib.inner_momentScores_of_mem
#print axioms Optimlib.maximumEntropy_certificate
#print axioms Optimlib.optimalValue_negEntropy
#print axioms Optimlib.Examples.entropy_zero_coordinate
#print axioms Optimlib.Examples.entropy_point_mass_gap
#print axioms Optimlib.Examples.maximumEntropy_uniform
#print axioms Optimlib.Examples.maximumEntropy_bernoulli
#print axioms Optimlib.Examples.maximumEntropy_boundary
