module

public import Optimlib.Analysis.RecordSchedule
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.ProfileRecord

open Finset Real

variable {W R D : ℝ} {e m A L i : ℕ} {p β B H η : ℝ} {u F : ℕ → ℝ}

private theorem tolerance {k t : ℕ} {s : ℝ} (hm : 1 ≤ m) (he : e ≤ m)
    (hW : (4 : ℝ) * m ≤ W ^ (0.005 : ℝ)) (hW' : 10 ≤ W) (hD : 1 ≤ D)
    (hd : D ≤ W ^ (0.002 * (m : ℝ))) (hr : W ^ m ≤ R)
    (hlo : (t : ℝ) + 2 ≤ k * (s - 40)) (hhi : (k : ℝ) * (s - 40) + 1 ≤ ↑(A - 1)) :
    let δ := 10 * (R ^ k) ^ (40 - s)
    (e : ℝ) * (R ^ (A - 1))⁻¹ ≤ δ ∧ (4 * (e : ℝ)) ^ e * D * δ ≤ (R ^ t)⁻¹ := by
  have hW₁ : 1 ≤ W := by linarith only [hW']
  have hW₀ := zero_lt_one.trans_le hW₁
  have hWR := (le_self_pow₀ hW₁ (Nat.ne_of_gt hm)).trans hr
  have hR₁ := hW₁.trans hWR
  have hR₀ := zero_lt_one.trans_le hR₁
  have he' : (e : ℝ) ≤ m := Nat.cast_le.mpr he
  have heW : 4 * (e : ℝ) ≤ W ^ (0.005 : ℝ) := by linarith only [he', hW]
  have heR : (e : ℝ) ≤ R := by
    refine (le_mul_of_one_le_left (Nat.cast_nonneg e) (by norm_num : (1 : ℝ) ≤ 4)).trans ?_
    exact heW.trans ((rpow_le_self_of_one_le hW₁ (by norm_num)).trans hWR)
  have hsize : (4 * (e : ℝ)) ^ e * D ≤ R := by
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) heW e) hd
      (zero_le_one.trans hD) (by positivity)).trans (le_trans ?_ hr)
    rw [← rpow_mul_natCast hW₀.le, ← rpow_add hW₀, ← rpow_natCast W m]
    exact rpow_le_rpow_of_exponent_le hW₁ (by linarith only [he', Nat.cast_nonneg (α := ℝ) m])
  dsimp only
  rw [← rpow_natCast_mul hR₀.le]
  constructor
  · calc
      _ ≤ R * (R ^ (A - 1))⁻¹ := mul_le_mul_of_nonneg_right heR (by positivity)
      _ = R ^ (1 - (↑(A - 1) : ℝ)) := by
        rw [rpow_sub_natCast hR₀.ne', rpow_one, div_eq_mul_inv]
      _ ≤ R ^ ((k : ℝ) * (40 - s)) := rpow_le_rpow_of_exponent_le hR₁ (by linarith only [hhi])
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (by norm_num)
  · rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul hsize (hW'.trans hWR)
      (by norm_num) hR₀.le) (by positivity)).trans ?_
    rw [← sq, ← rpow_two, ← rpow_add hR₀, ← rpow_natCast R t, ← rpow_neg hR₀.le]
    exact rpow_le_rpow_of_exponent_le hR₁ (by linarith only [hlo])

theorem power_tolerance (hm : 1 ≤ m) (he : e ≤ m) (hW : (4 : ℝ) * m ≤ W ^ (0.005 : ℝ))
    (hW' : 10 ≤ W) (hD : 1 ≤ D) (hd : D ≤ W ^ (0.002 * (m : ℝ))) (hr : W ^ m ≤ R)
    (h : PowerGrid.Bounds A L p β u F) (hi : i ∈ Ioc 0 L) :
    let δ := 10 * R ^ (40 - PowerGrid.scale A L u i)
    let t := PowerGrid.costIndex (PowerGrid.scale A L u i)
    (e : ℝ) * (R ^ (A - 1))⁻¹ ≤ δ ∧ (4 * (e : ℝ)) ^ e * D * δ ≤ (R ^ t)⁻¹ := by
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  have hL : 1 ≤ L := (show 1 ≤ i from hi₀).trans hiL
  have hmem : i ∈ Set.Icc 1 L := ⟨hi₀, hiL⟩
  have hlo := h.first.trans_le (h.forward_mono.monotoneOn ⟨le_rfl, hL⟩ hmem hi₀)
  have hhi := h.forward_mono.monotoneOn hmem ⟨hL, le_rfl⟩ hiL
  rw [show PowerGrid.scale A L u L = _ from ite_eq_left rfl] at hhi
  let s := PowerGrid.scale A L u i
  have ht := tolerance (A := A) (k := 1) (s := s) (t := PowerGrid.costIndex s)
    hm he hW hW' hD hd hr
  simp only [Nat.cast_one, one_mul, pow_one] at ht
  apply ht
  · have hf : 1 ≤ ⌊s - 41⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hlo])
    rw [PowerGrid.costIndex, Nat.cast_sub hf, Nat.cast_one]
    linarith only [Nat.floor_le (by linarith only [hlo] : 0 ≤ s - 41)]
  · have hA : 1 ≤ A := by exact_mod_cast (show 1 ≤ (A : ℝ) by linarith only [hlo, hhi])
    rw [Nat.cast_sub hA, Nat.cast_one]
    linarith only [hhi]

theorem small_tolerance (hm : 1 ≤ m) (he : e ≤ m) (hW : (4 : ℝ) * m ≤ W ^ (0.005 : ℝ))
    (hW' : 10 ≤ W) (hD : 1 ≤ D) (hd : D ≤ W ^ (0.002 * (m : ℝ))) (hr : W ^ m ≤ R)
    (h : RecordGrid.Bounds A e B H β η F) (hi : i ∈ Ioc 0 (RecordGrid.stages η)) :
    let δ := 10 * (R ^ RecordGrid.step A η) ^ (40 - (RecordGrid.scale A η i : ℝ))
    let t := RecordGrid.forwardIndex A η i
    (e : ℝ) * (R ^ (A - 1))⁻¹ ≤ δ ∧ (4 * (e : ℝ)) ^ e * D * δ ≤ (R ^ t)⁻¹ := by
  obtain ⟨hi₀, hiL⟩ := mem_Ioc.mp hi
  have hstep : 1 ≤ (RecordGrid.step A η : ℝ) := by
    exact_mod_cast (show 1 ≤ RecordGrid.step A η from h.step_pos)
  apply tolerance hm he hW hW' hD hd hr
  · have hlo : 42 ≤ RecordGrid.scale A η i :=
      le_trans (by decide) (h.first.trans (h.strictMono.monotone hi₀))
    rw [RecordGrid.forwardIndex, Nat.cast_mul, Nat.cast_sub hlo, Nat.cast_ofNat]
    linarith only [hstep]
  · have hs := (h.strictMono.monotone hiL).trans ((Nat.le_add_right _ _).trans h.last)
    have hhi := (Nat.mul_le_mul_left _ hs).trans h.precision_le
    rw [← Nat.cast_le (α := ℝ), Nat.cast_mul] at hhi
    linarith only [hstep, hhi]

end Optimlib.ProfileRecord
