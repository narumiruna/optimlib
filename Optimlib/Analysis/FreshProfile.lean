module

public import Optimlib.Analysis.ShortInterval
public import Optimlib.Analysis.RecordSchedule
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.ProfileRecord

open Finset Real PairedSavings RationalSubspace
open scoped BigOperators

variable {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
  {W R ρ a H B p β η : ℝ} {e A i L M : ℕ} {F u : ℕ → ℝ}

variable [DecidableEq ι]

def Fresh (W : ℝ) (v : EuclideanSpace ℝ ι) (ρ a : ℝ) : Prop :=
  ∀ ⦃M : ℕ⦄, W ^ (0.25 : ℝ) ≤ (M : ℝ) → (M : ℝ) ≤ 2 * W →
    ∀ (q : ι → ℝ) (c : ℝ),
      (𝔼 x : ι → Fin M,
        if |(∑ i, (q i + (x i).val) * v i) - c| ≤ 10 * ρ then (1 : ℝ) else 0) ≤ W ^ (-a)

theorem Fresh.transfer (h : Fresh W v ρ a)
    (h₁ : W ^ (0.25 : ℝ) ≤ (M : ℝ)) (h₂ : (M : ℝ) ≤ 2 * W)
    (q : ι → ℝ) (c : ℝ) (f : (ι → Fin M) → ℝ)
    (hf : ∀ x, |(∑ i, (q i + (x i).val) * v i) - c - f x| ≤ 5 * ρ) :
    (𝔼 x, if |f x| ≤ 5 * ρ then (1 : ℝ) else 0) ≤ W ^ (-a) := by
  refine le_trans ?_ (h h₁ h₂ q c)
  apply expect_le_expect
  intro x _
  by_cases hx : |f x| ≤ 5 * ρ
  · have he := abs_sub_le ((∑ i, (q i + (x i).val) * v i) - c) (f x) 0
    rw [sub_zero, sub_zero] at he
    rw [ite_eq_left hx, ite_eq_left (by linarith only [he, hx, hf x])]
  · rw [ite_eq_right hx]
    split <;> norm_num

structure FreshProfile (W R : ℝ) (v : EuclideanSpace ℝ ι) (F : ℕ → ℝ) : Prop where
  width : 16 ≤ W
  scale : 10 ≤ R
  size : 2 * (Fintype.card ι : ℝ) ≤ W ^ (0.01 : ℝ)
  precision : W ^ (3 * Fintype.card ι) ≤ R
  norm : R⁻¹ < ‖v‖
  profile : ∀ j, F j ≤ ApproximationProfile.F W R v j

private theorem FreshProfile.stage (h : FreshProfile W R v F) {j k : ℕ} {s : ℝ}
    (hj : 0 < j) (ht : (j : ℝ) + 2 ≤ k * (s - 40)) (hf : a - 0.001 < F j) :
    Fresh W v ((R ^ k) ^ (40 - s)) (a + 0.04) := by
  have hw : 1 ≤ W := by linarith only [h.width]
  have hr : 1 ≤ R := by linarith only [h.scale]
  have hr₀ := zero_lt_one.trans_le hr
  have hδ : 10 * (R ^ k) ^ (40 - s) ≤ (R ^ (j + 1))⁻¹ := by
    refine (mul_le_mul_of_nonneg_right h.scale (by positivity)).trans ?_
    rw [← rpow_natCast_mul hr₀.le, mul_comm, ← rpow_add_one hr₀.ne',
      ← rpow_natCast R (j + 1), ← rpow_neg hr₀.le, Nat.cast_add, Nat.cast_one]
    exact rpow_le_rpow_of_exponent_le hr (by linarith only [ht])
  intro M h₁ h₂ q c
  refine (short_interval_of_scale q c h.width h.size h.precision h₁ h₂ hj
    (by positivity) hδ h.norm).trans ?_
  exact rpow_le_rpow_of_exponent_le hw (by linarith only [h.profile j, hf])

private theorem FreshProfile.power_stage (h : FreshProfile W R v F) {s : ℝ}
    (hj : 0 < PowerGrid.costIndex s) (hf : a - 0.001 < F (PowerGrid.costIndex s)) :
    Fresh W v (R ^ (40 - s)) (a + 0.04) := by
  have ht : 1 ≤ ⌊s - 41⌋₊ := by unfold PowerGrid.costIndex at hj; omega
  have hs := (Nat.le_floor_iff' (by decide : 1 ≠ 0)).mp ht
  rw [Nat.cast_one] at hs
  have h₁ : (PowerGrid.costIndex s : ℝ) + 2 ≤ (1 : ℕ) * (s - 40) := by
    rw [PowerGrid.costIndex, Nat.cast_sub ht, Nat.cast_one]
    linarith only [Nat.floor_le (by linarith only [hs] : 0 ≤ s - 41)]
  simpa only [pow_one] using h.stage hj h₁ hf

theorem FreshProfile.power (h : FreshProfile W R v F) (grid : PowerGrid.Bounds A L p β u F)
    (hi : i ∈ Ioc 0 L) :
    Fresh W v (R ^ (40 - PowerGrid.scale A L u i)) (forward β (PowerGrid.fraction p u) i) ∧
    Fresh W v (R ^ (40 - PowerGrid.reverseScale A L p u i)) (PowerGrid.reverseExponent L p β u i) := by
  have hs := grid.stage i hi
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  rw [forward, ite_eq_right hi₀.ne', PowerGrid.reverseExponent, ite_eq_right hiL.not_gt]
  exact ⟨h.power_stage (mem_Ioc.mp hs.forward_mem).1 hs.forward_cost,
    h.power_stage (mem_Ioc.mp hs.reverse_mem).1 hs.reverse_cost⟩

private theorem FreshProfile.small_stage (h : FreshProfile W R v F) {s k : ℕ}
    (hj : 0 < k * (s - 42)) (hf : a - 0.001 < F (k * (s - 42))) :
    Fresh W v ((R ^ k) ^ (40 - (s : ℝ))) (a + 0.04) := by
  have hk := Nat.pos_of_mul_pos_right hj
  have hs := Nat.pos_of_mul_pos_left hj
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine h.stage hj ?_ hf
  rw [Nat.cast_mul, Nat.cast_sub (by omega : 42 ≤ s), Nat.cast_ofNat]
  linarith only [hk']

theorem FreshProfile.small (h : FreshProfile W R v F) (grid : RecordGrid.Bounds A e B H β η F)
    (hi : i ∈ Ioc 0 (RecordGrid.stages η)) :
    let r := R ^ RecordGrid.step A η
    let s := (RecordGrid.scale A η i : ℝ)
    Fresh W v (r ^ (40 - s)) (forward β (RecordGrid.fraction η) i) ∧
    Fresh W v (r ^ (40 - ((RecordGrid.precision A η : ℝ) - s)))
      (RecordGrid.reverseExponent η β i) := by
  have hs := grid.stage i hi
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  have hle : RecordGrid.scale A η i ≤ RecordGrid.precision A η :=
    (grid.strictMono.monotone hiL).trans ((Nat.le_add_right _ _).trans grid.last)
  dsimp only
  rw [forward, ite_eq_right hi₀.ne', RecordGrid.reverseExponent, ite_eq_right hiL.not_gt,
    ← Nat.cast_sub hle, RecordGrid.fraction, RecordGrid.fraction, Nat.cast_sub hi₀, Nat.cast_one]
  exact ⟨h.small_stage (mem_Ioc.mp hs.forward_mem).1 hs.forward_cost,
    h.small_stage (mem_Ioc.mp hs.reverse_mem).1 hs.reverse_cost⟩

end Optimlib.ProfileRecord
