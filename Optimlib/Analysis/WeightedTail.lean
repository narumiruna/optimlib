module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace Optimlib

theorem weighted_tail_moment_le {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (τ : Ω → ℕ) (w : Ω → ℝ) (bad : Ω → Prop) [DecidablePred bad]
    {S D : ℕ} {r : ℕ} {H : ℝ}
    (hH : 0 < H) (hw : ∀ u, 0 ≤ w u) (hm : (𝔼 u, w u) = 1)
    (h₂ : (𝔼 u, (w u) ^ 2) ≤ H ^ 4)
    (hb : (𝔼 u, if bad u then (1 : ℝ) else 0) ≤ (H ^ 8)⁻¹)
    (hfast : ∀ u, ¬ bad u → τ u ≤ S) (hmax : ∀ u, τ u ≤ S * D)
    (hD : (D : ℝ) ^ r ≤ H) :
    (𝔼 u, if S < τ u then w u else 0) ≤ (H ^ 2)⁻¹ ∧
    (𝔼 u, w u * (τ u : ℝ) ^ r) ≤ (1 + H⁻¹) * (S : ℝ) ^ r := by
  have hbad : (𝔼 u, if bad u then w u else 0) ≤ (H ^ 2)⁻¹ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hcs := expect_mul_sq_le_sq_mul_sq univ w (fun u => if bad u then (1 : ℝ) else 0)
    simp [mul_ite, ite_pow] at hcs
    calc
      _ ≤ H ^ 4 * (H ^ 8)⁻¹ := hcs.trans (mul_le_mul h₂ hb (by positivity) (by positivity))
      _ = _ := by
        rw [inv_pow, ← pow_mul, show 8 = 4 + 4 from rfl, pow_add, mul_inv,
          mul_inv_cancel_left₀ (pow_ne_zero _ hH.ne')]
  constructor
  · refine le_trans (expect_le_expect ?_) hbad
    intro u _
    by_cases hu : bad u
    · split <;> simp [hw]
    · simp [hu, not_lt.mpr (hfast u hu)]
  calc
    _ ≤ 𝔼 u, (w u + (if bad u then w u else 0) * H) * (S : ℝ) ^ r := by
      refine expect_le_expect fun u _ => ?_
      have huw := hw u
      split
      · calc
          _ ≤ w u * ((S * D : ℕ) : ℝ) ^ r := by gcongr; exact hmax u
          _ ≤ w u * H * (S : ℝ) ^ r := by
            rw [Nat.cast_mul, mul_pow, mul_comm ((S : ℝ) ^ r), ← mul_assoc]
            gcongr
          _ ≤ _ := by gcongr; exact le_add_of_nonneg_left huw
      · rename_i hu
        rw [zero_mul, add_zero]
        gcongr
        exact hfast u hu
    _ = (1 + (𝔼 u, if bad u then w u else 0) * H) * (S : ℝ) ^ r := by
      rw [← expect_mul, expect_add_distrib, hm, ← expect_mul]
    _ ≤ (1 + (H ^ 2)⁻¹ * H) * (S : ℝ) ^ r := by gcongr
    _ = _ := by rw [sq, mul_inv, inv_mul_cancel_right₀ hH.ne']

end Optimlib
