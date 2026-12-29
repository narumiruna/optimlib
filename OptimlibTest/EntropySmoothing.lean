import Optimlib

set_option autoImplicit false

open Real

namespace Optimlib.Examples.EntropySmoothing

variable {ι : Type*} [Fintype ι] [Nonempty ι] {τ : ℝ}

theorem uniform_step (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    let p := gradient (fun y => τ * logSumExp (τ⁻¹ • y) - τ * log (Fintype.card ι)) x
    p = entropyProx (softmax 0) (τ⁻¹ • -x) ∧
      IsBregmanStep (probabilitySimplex ι) (positiveSimplex ι) negEntropyGrad
        (softmax 0) (τ⁻¹ • -x) p := by
  intro p
  have he : p = entropyProx (softmax 0) (τ⁻¹ • -x) := by
    unfold p entropyProx
    rw [(hasGradientAt_entropySmoothing hτ x).gradient]
    let c := -logSumExp (0 : EuclideanSpace ℝ ι)
    have hshift : (WithLp.toLp 2 fun i =>
        log (softmax (0 : EuclideanSpace ℝ ι) i) - (τ⁻¹ • -x) i) =
        τ⁻¹ • x + c • WithLp.toLp 2 (fun _ => (1 : ℝ)) := by
      ext i
      simp [log_softmax, c]
      ring
    rw [hshift]
    ext i
    apply log_injOn_pos (softmax_pos _ _) (softmax_pos _ _)
    rw [log_softmax, log_softmax, logSumExp_add_const]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  exact isBregmanProx_entropyProx ι _ (softmax_mem_positiveSimplex _) _

local notation "V" => EuclideanSpace ℝ (Fin 2)

theorem tied_maximum (hτ : 0 < τ) :
    fenchelConjugate (regularizedPenalty (convexIndicator (probabilitySimplex (Fin 2)))
      shiftedNegEntropy τ) 0 = 0 ∧
    gradient (fun y : V => τ * logSumExp (τ⁻¹ • y) - τ * log 2) 0 = !₂[1 / 2, 1 / 2] ∧
    shiftedNegEntropy (!₂[1, 0] : V) = log 2 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [fenchelConjugate_regularized_simplex hτ]
    norm_num [logSumExp, Fin.sum_univ_two]
  · have h := (hasGradientAt_entropySmoothing hτ (0 : V)).gradient
    norm_num at h
    rw [h]
    exact PiLp.ext (by norm_num [softmax, Fin.sum_univ_two, Fin.forall_fin_two])
  · norm_num [shiftedNegEntropy, negEntropy, Fin.sum_univ_two]

theorem singleton_exact (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 1)) :
    fenchelConjugate (regularizedPenalty (convexIndicator (probabilitySimplex (Fin 1)))
      shiftedNegEntropy τ) x = (x 0 : EReal) := by
  rw [fenchelConjugate_regularized_simplex hτ]
  simp [logSumExp, hτ.ne']

theorem wrong_sign :
    entropyProx (softmax 0) (!₂[1, 0] : V) ≠ softmax (!₂[1, 0] : V) := by
  intro h
  have hr := congrArg (fun p : V => log (p 0) - log (p 1)) h
  norm_num [entropyProx, log_softmax] at hr
  linarith

end Optimlib.Examples.EntropySmoothing

#print axioms Optimlib.probabilitySimplex_apply_mem_Icc
#print axioms Optimlib.hasDerivAt_mul_log_sub_half_sq
#print axioms Optimlib.strongConvexOn_negEntropy
#print axioms Optimlib.shiftedNegEntropy
#print axioms Optimlib.isSmoothingData_shiftedNegEntropy
#print axioms Optimlib.supportFunction_probabilitySimplex
#print axioms Optimlib.fenchelConjugate_regularized_simplex
#print axioms Optimlib.entropySmoothing_bounds
#print axioms Optimlib.hasGradientAt_entropySmoothing
#print axioms Optimlib.Examples.EntropySmoothing.uniform_step
#print axioms Optimlib.Examples.EntropySmoothing.tied_maximum
#print axioms Optimlib.Examples.EntropySmoothing.singleton_exact
#print axioms Optimlib.Examples.EntropySmoothing.wrong_sign
