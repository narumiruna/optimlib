/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! Boundary tests and explicit entropy steps on one and two simplices. -/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.EntropyMirrorProx

local notation "V" => EuclideanSpace ℝ (Fin 2)

/-- A point mass can test the divergence but cannot serve as the reference. -/
theorem pointMass_test :
    let u : V := !₂[1, 0]
    let x : V := !₂[1 / 2, 1 / 2]
    u ∈ probabilitySimplex (Fin 2) ∧ u ∉ positiveSimplex (Fin 2) ∧
      bregman negEntropy negEntropyGrad u x = Real.log 2 ∧
      ‖u - x‖ ^ 2 / 2 ≤ relativeEntropy u x := by
  intro u x
  have hu : u ∈ probabilitySimplex (Fin 2) := by
    norm_num [u, mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  have hx : x ∈ positiveSimplex (Fin 2) := by
    norm_num [x, positiveSimplex, mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  refine ⟨hu, fun h => lt_irrefl (0 : ℝ) (h.2 1), ?_, half_norm_sub_sq_le_relativeEntropy hu hx⟩
  rw [bregman_negEntropy hu hx]
  norm_num [relativeEntropy, Fin.sum_univ_two, u, x]

/-- The totalized logarithm at zero does not give a support of positive modulus:
the proposed divergence between two different point masses would vanish. -/
theorem no_boundary_centers (σ : ℝ) :
    ¬ IsBregmanOn (probabilitySimplex (Fin 2)) (probabilitySimplex (Fin 2))
      negEntropy negEntropyGrad σ := by
  intro h
  have h₁ : (!₂[1, 0] : V) ∈ probabilitySimplex (Fin 2) := by
    norm_num [mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  have h₂ : (!₂[0, 1] : V) ∈ probabilitySimplex (Fin 2) := by
    norm_num [mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  have hs := h.support _ h₁ _ h₂
  norm_num [PiLp.norm_sq_eq_of_L2, bregman, negEntropy, negEntropyGrad, PiLp.inner_apply,
    Fin.sum_univ_two] at hs
  linarith [h.pos]

/-- Charging the first action `log 2` halves its unnormalized weight. -/
theorem tilted_uniform :
    let x : V := !₂[1 / 2, 1 / 2]
    let v : V := !₂[Real.log 2, 0]
    entropyProx x v = !₂[1 / 3, 2 / 3] ∧
      minimizers (fun u => ⟪v, u⟫ + bregman negEntropy negEntropyGrad u x)
        (probabilitySimplex (Fin 2)) = {(!₂[1 / 3, 2 / 3] : V)} := by
  intro x v
  have hx : x ∈ positiveSimplex (Fin 2) := by
    norm_num [x, positiveSimplex, mem_probabilitySimplex, Fin.sum_univ_two, Fin.forall_fin_two]
  have hp : entropyProx x v = !₂[1 / 3, 2 / 3] := by
    apply PiLp.ext
    norm_num [entropyProx, softmax, x, v, Fin.sum_univ_two, Fin.forall_fin_two, Real.exp_sub,
      Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num), Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
  refine ⟨hp, ?_⟩
  rw [← hp]
  exact (isBregmanProx_entropyProx _ x hx v).minimizers_eq (isBregmanOn_negEntropy _)

/-- Two blocks of different sizes retain mass one separately after the step. -/
theorem separate_normalizers (v : WithLp 2 (V × EuclideanSpace ℝ (Fin 1))) :
    let z := WithLp.toLp 2 (softmax (0 : V), softmax (0 : EuclideanSpace ℝ (Fin 1)))
    pairEntropyProx z v ∈ positiveSimplexPair (Fin 2) (Fin 1) ∧
      (∑ i, (pairEntropyProx z v).fst i) = 1 ∧ (pairEntropyProx z v).snd 0 = 1 := by
  intro z
  have hz : z ∈ positiveSimplexPair (Fin 2) (Fin 1) :=
    ⟨softmax_mem_positiveSimplex _, softmax_mem_positiveSimplex _⟩
  have hp := (isBregmanProx_pairEntropyProx _ _ z hz v).1
  exact ⟨hp, hp.1.1.2, by simpa using hp.2.1.2⟩

end Optimlib.Examples.EntropyMirrorProx

#print axioms Optimlib.convexOn_mul_log_sub_half_sq
#print axioms Optimlib.positiveSimplex
#print axioms Optimlib.negEntropyGrad
#print axioms Optimlib.hasGradientAt_negEntropy
#print axioms Optimlib.bregman_negEntropy
#print axioms Optimlib.half_norm_sub_sq_le_relativeEntropy
#print axioms Optimlib.isBregmanOn_negEntropy
#print axioms Optimlib.entropyProx
#print axioms Optimlib.softmax_mem_positiveSimplex
#print axioms Optimlib.isBregmanProx_entropyProx
#print axioms Optimlib.relativeEntropy_softmax_zero_le
#print axioms Optimlib.simplexPair
#print axioms Optimlib.positiveSimplexPair
#print axioms Optimlib.convex_simplexPair
#print axioms Optimlib.pairNegEntropy
#print axioms Optimlib.pairNegEntropyGrad
#print axioms Optimlib.pairEntropyProx
#print axioms Optimlib.hasGradientAt_pairNegEntropy
#print axioms Optimlib.bregman_pairNegEntropy
#print axioms Optimlib.isBregmanOn_pairNegEntropy
#print axioms Optimlib.isBregmanProx_pairEntropyProx
#print axioms Optimlib.Examples.EntropyMirrorProx.pointMass_test
#print axioms Optimlib.Examples.EntropyMirrorProx.no_boundary_centers
#print axioms Optimlib.Examples.EntropyMirrorProx.tilted_uniform
#print axioms Optimlib.Examples.EntropyMirrorProx.separate_normalizers
