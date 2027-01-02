module

public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
public import Optimlib.Cone.PositiveSemidefinite.TranslationProbability
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open ProfileRecord RecordPrecision SymmetricMatrix TranslationCount
open scoped BigOperators Classical RealInnerProductSpace

variable {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m) {B C ξ : ℝ}

local notation "W" => (2 : ℝ) ^ ℓ
local notation "N" => inputBits P GridNoise.full ℓ
local notation "D" => (2 : ℝ) ^ (10 * N)
local notation "R" => (2 : ℝ) ^ bits m N C
local notation "T" => horizon m B ξ
local notation "ε" => ((2 : ℝ) ^ precision m N B C ξ)⁻¹
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)

private theorem record_translation_precision (hp : Parameters m B C ξ) :
    TranslationCount.Precision (2 ^ ℓ) m ((R) ^ T)⁻¹ (16 * (D) ^ 4 * ε) := by
  intro a b q ha hb hq
  obtain ⟨hD, -, -, hw, -⟩ := P.full_grid_data_bounds ℓ
  rw [Nat.cast_pow, Nat.cast_ofNat] at hq
  have ht := ((P.record_bounds ℓ hp).budget hp).cross (P.inputBits_pos .full ℓ) ha.le hb.le
    (hq.trans hw) le_rfl
  simpa only [one_pow] using (TranslationError.negligible hD (le_refl 1) ht).1.le

theorem record_high_le (hn : 2 ≤ n)
    (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W) (hp : Parameters m B C ξ)
    (pair : Draw .full n m ℓ → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Sym2 (Fin n)) → Prop)
    (hpair : (P.b ≠ 0 ∧ ∀ u x y, pair u x y →
      |sdpPrimalMargin A[u] P.rhs| ≤ ε ∧ PrimalMarginPair A[u] P.rhs x (coef.symm y)) ∨
      (¬ P.cost.toMatrix.PosSemidef ∧ ∀ u x y, pair u x y →
      |sdpDualMargin A[u] P.cost| ≤ ε ∧ DualMarginPair A[u] P.cost x (coef.symm y))) :
    (𝔼 u, if ∃ x y, pair u x y ∧ HighCost W R (ξ * m) T x ∧ HighCost W R (ξ * m) T y
      then (1 : ℝ) else 0) ≤ (W) ^ (-(ξ * m) / 2) := by
  have hw' : (n : ℝ) ^ 100000 ≤ ((2 ^ ℓ : ℕ) : ℝ) := by rwa [Nat.cast_pow, Nat.cast_ofNat]
  have hK : 0 < ξ * m := by linarith only [hp.cost]
  have hK' := mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)
  obtain ⟨hD, -, -, -, ha, -, hmin, hgap⟩ := P.full_grid_data_bounds ℓ
  have ht := ((P.record_bounds ℓ hp).budget hp).tolerance (P.inputBits_pos .full ℓ)
  rw [show (2 : ℝ) ^ ℓ = ((2 ^ ℓ : ℕ) : ℝ) by rw [Nat.cast_pow, Nat.cast_ofNat]]
  refine high_cost_expect_le hn (NeZero.pos m) hd hw' hK hK' (by positivity)
    (P.record_translation_precision hp)
    P.rows _ (fun u x Z => pair u x (coef Z)) ?_ ?_
  · rintro u ⟨x, y, hu, hx, hy⟩
    refine ⟨x, coef.symm y, ?_, hx, ?_⟩ <;> rwa [LinearEquiv.apply_symm_apply]
  · intro u v x x' Z Z' hu hv
    rcases hpair with ⟨hb, hpr⟩ | ⟨hc, hdu⟩
    · obtain ⟨hf, hx⟩ := hpr _ _ _ hu
      obtain ⟨hf', hx'⟩ := hpr _ _ _ hv
      rw [LinearEquiv.symm_apply_apply] at hx hx'
      exact hx.cross_le hx' (by linarith only [hD]) (by positivity) ht
        (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hz) (hmin hb) hf hf'
    · obtain ⟨hf, hx⟩ := hdu _ _ _ hu
      obtain ⟨hf', hx'⟩ := hdu _ _ _ hv
      rw [LinearEquiv.symm_apply_apply] at hx hx'
      exact hx.cross_le hx' (by linarith only [hD]) (by positivity) ht
        (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha v) hz) (hgap hc) hf hf'

end Optimlib.DenseSDP
