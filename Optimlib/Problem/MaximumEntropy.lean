/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.LogSumExp
public import Optimlib.Duality.Minimax
public import Optimlib.Problem.Basic

/-!
# Maximum entropy with a prescribed moment

A finite multiplier whose softmax has the right moment certifies the unique optimizer.
The certificate does not assume that every feasible moment admits such a multiplier.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Taking coordinates identifies probability vectors with mixed strategies. -/
theorem mem_probabilitySimplex_iff_mem_mixedStrategies {p : EuclideanSpace ℝ ι} :
    p ∈ probabilitySimplex ι ↔ p.ofLp ∈ mixedStrategies ι := Iff.rfl

/-- Distributions for which the expectation of the feature vector `a` equals `b`. -/
def momentSimplex (a : ι → H) (b : H) : Set (EuclideanSpace ℝ ι) :=
  {p ∈ probabilitySimplex ι | ∑ i, p i • a i = b}

/-- Scores for the exponential family with feature vectors `a` and parameter `u`. -/
noncomputable def momentScores (a : ι → H) (u : H) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => ⟪u, a i⟫

variable (a : ι → H) (b u : H)

theorem inner_momentScores_of_mem {p : EuclideanSpace ℝ ι} (hp : p ∈ momentSimplex a b) :
    ⟪momentScores a u, p⟫ = ⟪u, b⟫ := by
  rw [← hp.2, inner_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Real.inner_apply, real_inner_smul_right, mul_comm]
    rfl

variable [Nonempty ι]

/-- Matching the moment suffices for unique maximum entropy, expressed by minimizing
negative entropy. The second conclusion gives the real objective at this distribution. -/
theorem maximumEntropy_certificate
    (hm : ∑ i, softmax (momentScores a u) i • a i = b) :
    minimizers negEntropy (momentSimplex a b) = {softmax (momentScores a u)} ∧
      negEntropy (softmax (momentScores a u)) = ⟪u, b⟫ - logSumExp (momentScores a u) := by
  have hp : softmax (momentScores a u) ∈ momentSimplex a b :=
    ⟨softmax_mem_probabilitySimplex _, hm⟩
  have he := (inner_sub_negEntropy_eq_logSumExp_iff _ hp.1).mpr rfl
  rw [inner_momentScores_of_mem a b u hp] at he
  have hmin : softmax (momentScores a u) ∈ minimizers negEntropy (momentSimplex a b) := by
    refine ⟨hp, fun q hq => ?_⟩
    have h := inner_sub_negEntropy_le_logSumExp (momentScores a u) hq.1
    rw [inner_momentScores_of_mem a b u hq] at h
    rw [← he] at h
    exact sub_le_sub_iff_left _ |>.mp h
  refine ⟨?_, by linarith⟩
  ext q
  rw [Set.mem_singleton_iff]
  refine ⟨fun hq => ?_, fun h => h.symm ▸ hmin⟩
  apply (inner_sub_negEntropy_eq_logSumExp_iff _ hq.1.1).mp
  rw [inner_momentScores_of_mem a b u hq.1, eq_of_mem_minimizers hq hmin]
  exact he

theorem optimalValue_negEntropy (hm : ∑ i, softmax (momentScores a u) i • a i = b) :
    optimalValue negEntropy (momentSimplex a b) =
      ((⟪u, b⟫ - logSumExp (momentScores a u) : ℝ) : EReal) := by
  obtain ⟨hmin, he⟩ := maximumEntropy_certificate a b u hm
  have hp : softmax (momentScores a u) ∈ minimizers negEntropy (momentSimplex a b) := by
    rw [hmin, Set.mem_singleton_iff]
  rw [(mem_minimizers_iff_optimalValue.mp hp).2, he]

end Optimlib
