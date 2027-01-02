module

public import Optimlib.Analysis.AuxiliaryRows
import Optimlib.Analysis.RowFactors

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset

namespace Optimlib.AuxiliaryRows

theorem stage_count_le_pow {W : ℝ} {m L : ℕ} (hW : 256 ≤ W) (hm : 1 ≤ m)
    (hL : (L : ℝ) ≤ 150 * Real.log m) : (L : ℝ) ≤ W ^ m := by
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  refine hL.trans (le_trans ?_ (one_add_mul_sub_le_pow (show -1 ≤ W by linarith) m))
  linarith only [Real.log_le_self hm'.le, mul_le_mul_of_nonneg_left hW hm'.le, hm']

theorem resolution_bounds {W : ℝ} {m L : ℕ} {p : ℕ → ℝ} (hW : 2 ≤ W) (hm : 1 ≤ m)
    (hL : 1 ≤ L) (hL' : (L : ℝ) ≤ W ^ m) (hp : Schedule L p) (hmin : (W ^ m)⁻¹ ≤ p L) :
    let J := ⌈1 / p L⌉₊
    let η := (W ^ (4 * m))⁻¹
    0 < J ∧ (J : ℝ) ≤ 2 * W ^ m ∧ 2 * L * η < 1 / (J : ℝ) ∧ (L : ℝ) * η < 1 ∧
      ∀ h ∈ Icc 1 L, 1 / ((J : ℝ) + 1) ≤ p h := by
  intro J η
  have hW₁ : 1 < W := by linarith
  have hpow := hW.trans (le_self_pow₀ hW₁.le (Nat.ne_of_gt hm))
  have hpL := hp.pos L (mem_Icc.mpr ⟨hL, le_rfl⟩)
  have hJ : 0 < J := Nat.ceil_pos.mpr (one_div_pos.mpr hpL)
  have hJ' : (J : ℝ) < 2 * W ^ m := by
    have hinv : 1 / p L ≤ W ^ m := (one_div_le hpL (by positivity)).mpr (by rwa [one_div])
    refine (Nat.ceil_lt_add_one (one_div_nonneg.mpr hpL.le)).trans_le ?_
    linarith only [hinv, hpow]
  refine ⟨hJ, hJ'.le, ?_, ?_, ?_⟩
  · unfold η
    rw [pow_mul', ← div_eq_mul_inv, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
    calc
      _ < 2 * W ^ m * (2 * W ^ m) :=
        mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (by gcongr) hJ' (by positivity) (by positivity)
      _ ≤ (W ^ m) ^ 2 * (W ^ m) ^ 2 := mul_self_le_mul_self (by positivity) (by rw [sq]; gcongr)
      _ = _ := by rw [← pow_add]
  · unfold η
    rw [mul_inv_lt_iff₀ (by positivity), one_mul]
    exact hL'.trans_lt (pow_lt_pow_right₀ hW₁ (by omega))
  · intro h hh
    have hanti : AntitoneOn p (Set.Icc 1 L) := by
      refine antitoneOn_of_le_sub_one Set.ordConnected_Icc fun i _ hi _ => ?_
      have hi' := mem_Icc.mpr hi
      exact (one_le_div (hp.pos i hi')).mp (ratio_ge hp hi')
    refine le_trans ?_ (hanti (mem_Icc.mp hh) ⟨hL, le_rfl⟩ (mem_Icc.mp hh).2)
    exact (one_div_le (by positivity) hpL).mpr
      ((Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one))

end Optimlib.AuxiliaryRows
