module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ShiftedGaussian

open MeasureTheory Real Set

private theorem kernel_integral {α q : ℝ} (hα : 0 < α) (hq : 0 ≤ q) :
    (∫ t : ℝ in Ioi 0, t ^ (α - 1) * exp (-((1 + q) * t))) =
      (1 + q) ^ (-α) * Gamma α := by
  have hq' : 0 < 1 + q := by positivity
  rw [integral_rpow_mul_exp_neg_mul_Ioi hα hq', one_div, inv_rpow hq'.le, rpow_neg hq'.le]

theorem inverse_power_sum_le {ι : Type*} (Z : Finset ι) (q : ι → ℝ)
    (hq : ∀ z ∈ Z, 0 ≤ q z) {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (h : ∀ t : ℝ, 0 < t → (∑ z ∈ Z, exp (-t * q z)) ≤ A + B * t ^ (β - α)) :
    (∑ z ∈ Z, (1 + q z) ^ (-α)) * Gamma α ≤ A * Gamma α + B * Gamma β := by
  let f := fun (z : ι) (t : ℝ) => t ^ (α - 1) * exp (-((1 + q z) * t))
  have hf (z : ι) (hz : z ∈ Z) : IntegrableOn (f z) (Ioi 0) := by
    apply Integrable.of_integral_ne_zero
    unfold f
    rw [kernel_integral hα (hq z hz)]
    have := hq z hz
    positivity
  have hA := (GammaIntegral_convergent hα).const_mul A
  have hB := (GammaIntegral_convergent hβ).const_mul B
  calc
    _ = ∫ t : ℝ in Ioi 0, ∑ z ∈ Z, f z t := by
      rw [integral_finsetSum Z hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz => (kernel_integral hα (hq z hz)).symm
    _ ≤ ∫ t : ℝ in Ioi 0, A * (exp (-t) * t ^ (α - 1)) +
        B * (exp (-t) * t ^ (β - 1)) := by
      refine setIntegral_mono_on (integrable_finsetSum Z hf) (hA.add hB) measurableSet_Ioi ?_
      intro t ht
      have ht' : 0 < t := ht
      calc
        _ = (exp (-t) * t ^ (α - 1)) * ∑ z ∈ Z, exp (-t * q z) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          unfold f
          rw [show -((1 + q z) * t) = -t + -t * q z by ring, exp_add]
          ring
        _ ≤ (exp (-t) * t ^ (α - 1)) * (A + B * t ^ (β - α)) :=
          mul_le_mul_of_nonneg_left (h t ht') (by positivity)
        _ = _ := by
          rw [show β - 1 = (α - 1) + (β - α) by ring]
          rw [rpow_add ht']
          ring
    _ = _ := by
      rw [integral_add hA hB, integral_const_mul, integral_const_mul,
        ← Gamma_eq_integral hα, ← Gamma_eq_integral hβ]

end Optimlib.ShiftedGaussian
