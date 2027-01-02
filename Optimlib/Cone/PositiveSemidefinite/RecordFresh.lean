module

public import Optimlib.Analysis.FreshProfile
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open ProfileRecord Real RecordPrecision SymmetricMatrix

variable {n m ℓ : ℕ} {B C ξ : ℝ} (P : DenseSDP n m)

local notation "W" => (2 : ℝ) ^ ℓ
local notation "N" => inputBits P GridNoise.full ℓ
local notation "R" => (2 : ℝ) ^ bits m N C

theorem record_fresh [NeZero m] (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ W) (hp : Parameters m B C ξ)
    {x : EuclideanSpace ℝ (Fin m)} {Y : SymmetricMatrix (Fin n)}
    (hx : ‖x.ofLp‖ = 1) (hY : Y.toMatrix.trace = 1) :
    let F := jointF W R x (coef Y)
    FreshProfile W R x F ∧ FreshProfile W R (coef Y) F := by
  intro F
  let d := n * (n + 1) / 2
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn'
  have h₁₆ : 16 ≤ W :=
    (by norm_num : (16 : ℝ) ≤ 2 ^ 4).trans
      ((pow_le_pow_left₀ zero_le_two hn' 4).trans ((pow_le_pow_right₀ hn₁ (by decide)).trans hw))
  have hW : 1 < W := by linarith only [h₁₆]
  have hs : 2 * (d : ℝ) ≤ (W) ^ (0.01 : ℝ) := by
    have hd' : d ≤ n ^ 2 := Nat.div_le_of_le_mul (by nlinarith only [hn])
    have hh := rpow_le_rpow (by positivity) hw (by norm_num : (0 : ℝ) ≤ 0.01)
    rw [← rpow_natCast_mul (Nat.cast_nonneg n),
      show ((100000 : ℕ) : ℝ) * 0.01 = ((1000 : ℕ) : ℝ) by norm_num, rpow_natCast] at hh
    refine le_trans ?_ ((pow_le_pow_right₀ hn₁ (by decide : 3 ≤ 1000)).trans hh)
    rw [pow_succ']
    exact mul_le_mul hn' (by exact_mod_cast hd') (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hN : m * d * ℓ ≤ N := by rw [inputBits_full]; unfold d; omega
  have hr : 3 * (N : ℝ) / m ≤ (bits m N C : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) (P.record_bounds ℓ hp).bits_lower
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base) (Nat.cast_nonneg _)
  have hR : (W) ^ (3 * d) ≤ R := by
    rw [← pow_mul, Nat.mul_comm ℓ]
    exact pow_le_pow_right₀ one_le_two (scale_bits_le (NeZero.pos m) hr hN)
  have hWR := (le_self_pow₀ hW.le (by unfold d; omega : 3 * d ≠ 0)).trans hR
  have h₁₀ : 10 ≤ R := by linarith only [hWR, h₁₆]
  have hsn : √(n : ℝ) < R := calc
    _ ≤ (n : ℝ) := sqrt_le_self_iff.mpr (Or.inr hn₁)
    _ < (n : ℝ) ^ 100000 := by
      exact lt_self_pow₀ (one_lt_two.trans_le hn') (by decide)
    _ ≤ _ := hw.trans hWR
  have hv : (R)⁻¹ < 1 / √(n : ℝ) := by
    rw [← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) hsn
  have hₓ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)
  have hxy := one_div_sqrt_card_le_norm_coef_of_trace_eq_one hY
  rw [Fintype.card_fin] at hxy
  have hcard : Fintype.card (Sym2 (Fin n)) = d := by
    rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (n + 1)]
  refine ⟨⟨h₁₆, h₁₀, ?_, ?_, ?_, fun _ => min_le_left _ _⟩,
    ⟨h₁₆, h₁₀, by rwa [hcard], by rwa [hcard], hv.trans_le hxy, fun _ => min_le_right _ _⟩⟩
  · rw [Fintype.card_fin]
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hd.le) zero_le_two).trans hs
  · rw [Fintype.card_fin]
    exact (pow_le_pow_right₀ hW.le (Nat.mul_le_mul_left 3 hd.le)).trans hR
  rw [hx] at hₓ
  exact hv.trans_le ((div_le_self zero_le_one (one_le_sqrt.mpr hn₁)).trans hₓ)

end Optimlib.DenseSDP
