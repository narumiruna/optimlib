module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset Real

namespace Optimlib.PowerGrid

theorem cost_lower {A s : ℕ} {B p β ν u : ℝ} {F : ℕ → ℝ}
    (hB : 1000000000000000 ≤ B) (hp : 1 ≤ p) (hp' : p ≤ 2) (hb : 0.03 ≤ β)
    (ht : B * β ^ p ≤ (A : ℝ)) (hν : ν ≤ 0.00001)
    (hF : ∀ t ∈ Ioc 0 A, β * ((t : ℝ) / A) ^ p⁻¹ - ν ≤ F t)
    (hs : s ∈ Ioc 0 A) (hu : 0 ≤ u) (hshift : (A : ℝ) * u ≤ s + 151) :
    β * u ^ p⁻¹ - 0.001 < F s := by
  have hp₀ := zero_lt_one.trans_le hp
  have hb₀ : 0 < β := by linarith only [hb]
  have hA : 0 < (A : ℝ) := Nat.cast_pos.mpr ((mem_Ioc.mp hs).1.trans_le (mem_Ioc.mp hs).2)
  have hle : u ≤ (s : ℝ) / A + 151 / A := by
    rwa [← add_div, le_div_iff₀' hA]
  have hi := inv_nonneg.mpr hp₀.le
  have hpow := (rpow_le_rpow hu hle hi).trans
    (rpow_add_le_add_rpow (by positivity) (by positivity) hi (inv_le_one_of_one_le₀ hp))
  have hloss : β * (151 / (A : ℝ)) ^ p⁻¹ ≤ 0.0001 := by
    rw [← rpow_le_rpow_iff (by positivity) (by norm_num) hp₀, mul_rpow hb₀.le (by positivity),
      rpow_inv_rpow (by positivity) hp₀.ne', ← mul_div_assoc, div_le_iff₀ hA]
    have hε : (0.0001 : ℝ) ^ (2 : ℝ) ≤ 0.0001 ^ p :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp'
    rw [rpow_two] at hε
    linarith only [mul_le_mul_of_nonneg_right hε hA.le, ht,
      mul_le_mul_of_nonneg_right hB (rpow_nonneg hb₀.le p)]
  linarith only [mul_le_mul_of_nonneg_left hpow hb₀.le, hloss, hν, hF s hs]

theorem first_scale {A : ℕ} {B p β u : ℝ}
    (hB : 1000000000000000 ≤ B) (hp : 1 ≤ p) (hp' : p ≤ 2) (hb : 0.03 ≤ β)
    (ht : B * β ^ p ≤ (A : ℝ)) (hu : (0.001 / (1 + β)) ^ p < u) :
    500 < ((A : ℝ) - 1) * u := by
  have hp₀ := zero_lt_one.trans_le hp
  have hb₀ : 0 < β := by linarith only [hb]
  have hB₀ : 0 < B := by linarith only [hB]
  let r := 0.001 / (1 + β)
  have hr : 0 < r := by unfold r; positivity
  have hr₁ : r ^ p ≤ 1 :=
    rpow_le_one hr.le ((div_le_one (by positivity)).mpr (by linarith only [hb])) hp₀.le
  have hbr : 0.00001 ≤ β * r := by
    unfold r
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hb]
  have hprod : (0.00001 : ℝ) ^ (2 : ℝ) ≤ β ^ p * r ^ p := by
    rw [← mul_rpow hb₀.le hr.le]
    exact (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp').trans
      (rpow_le_rpow (by norm_num) hbr hp₀.le)
  rw [rpow_two] at hprod
  have hfirst : 500 < ((A : ℝ) - 1) * r ^ p := by
    linarith only [hr₁, mul_le_mul_of_nonneg_left hprod hB₀.le, hB,
      mul_le_mul_of_nonneg_right ht (rpow_nonneg hr.le p)]
  have hA := pos_of_mul_pos_left (lt_trans (by norm_num : (0 : ℝ) < 500) hfirst)
    (rpow_nonneg hr.le p)
  exact hfirst.trans (mul_lt_mul_of_pos_left hu hA)

def costIndex (s : ℝ) : ℕ := ⌊s - 41⌋₊ - 1

theorem costIndex_bounds {u s : ℝ} {A : ℕ} (hu : u ≤ 1) (hs : 100 ≤ s)
    (hs' : s ≤ A) (hclose : ((A : ℝ) - 1) * u ≤ s + 100) :
    costIndex s ∈ Ioc 0 A ∧ (A : ℝ) * u ≤ (costIndex s : ℝ) + 151 := by
  have hl : 2 ≤ ⌊s - 41⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hh : ⌊s - 41⌋₊ ≤ A := Nat.floor_le_of_le (by linarith)
  rw [costIndex, mem_Ioc, Nat.cast_sub (by omega), Nat.cast_one]
  exact ⟨by omega, by linarith only [hclose, hu, Nat.lt_floor_add_one (s - 41)]⟩

end Optimlib.PowerGrid
