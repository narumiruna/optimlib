module

public import Optimlib.Analysis.PivotSchedule
public import Optimlib.Cone.PositiveSemidefinite.StageFactorization
import Optimlib.Analysis.WitnessRegularization

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open PairedPivot RecordPrecision SymmetricMatrix
open scoped Matrix.Norms.L2Operator

variable {n m ℓ L r b : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)
  {u : Draw .full n m ℓ} {t : ℝ} {x : EuclideanSpace ℝ (Fin m)}
  {Y Y₀ : SymmetricMatrix (Fin n)} {s g : ℕ → ℝ}

local notation "r₀" => bits m (inputBits P GridNoise.full ℓ) C
local notation "R" => ((2 : ℝ) ^ r₀) ^ r
local notation "q" => ((R) ^ b)⁻¹
local notation "M[" a "]" => SymmetricMatrix.toMatrix (stageMatrix P (r₀ * r) a t x)

theorem exists_record_pivots (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hsch : Schedule L b s g) (hr : 1 ≤ r) (hT : r * b ≤ horizon m B ξ)
    (hx : ‖x.ofLp‖ = 1) (hY : Y.toMatrix.PosSemidef) (htr : Y.toMatrix.trace = 1)
    (hs : P.SlackBounds u x Y t r₀ (horizon m B ξ)) (he : ‖Y₀ - Y‖ ≤ q) :
    let H := (Y₀ + (2 * q) • (1 : SymmetricMatrix (Fin n))).toMatrix
    H.PosDef ∧ 1 ≤ H.trace ∧ M[0].PosDef ∧ ∃ σ U d, Factors H U σ d R ∧
      ∀ i ∈ Set.Icc 1 L, (kept d ((R) ^ s i)⁻¹).Nonempty ∧ M[g i].PosDef ∧
        Stage (P.slack u t x).toMatrix Y.toMatrix H M[0] M[g i] R ((R) ^ g i)
          ((R) ^ s i)⁻¹ q := by
  intro H
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn₂
  have hpow := (P.factor_scale hn hw hp).trans (le_self_pow₀ (one_le_pow₀ one_le_two) (Nat.ne_of_gt hr))
  have hdim : 4 * (n : ℝ) ≤ R := by
    have hh : 4 ≤ (n : ℝ) ^ 2 := by nlinarith only [hn₂]
    refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ]
    exact (pow_le_pow_right₀ hn₁ (by nlinarith)).trans hpow
  have hR : 4 ≤ R := by linarith only [hdim, hn₂]
  have hR₁ : 1 ≤ R := by linarith only [hR]
  have hR₀ := zero_lt_one.trans_le hR₁
  have hq : 0 < q := by positivity
  obtain ⟨hH, hhy, ht⟩ := regularization hR hdim hY htr hq he
  obtain ⟨σ, U, d, hf⟩ := exists_factors hn hpow hH
  have hsy : ‖(P.slack u t x).toMatrix * Y.toMatrix‖ ≤ 2 * q := by
    refine (Matrix.l2_opNorm_le_frobenius_norm _).trans (hs.product.trans ?_)
    rw [pow_mul (2 ^ r₀ : ℝ) r b |>.symm]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ (one_le_pow₀ one_le_two) hT)) zero_le_two
  refine ⟨hH, ht, (P.record_stage_bounds hn hd hw hp hr le_rfl hx hs).1, σ, U, d, hf, ?_⟩
  intro i hi
  have hz : 0 < ((R) ^ s i)⁻¹ := by positivity
  have hz' : (n : ℝ) * ((R) ^ s i)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    refine lt_of_lt_of_le ?_ (Real.rpow_le_rpow_of_exponent_le hR₁ (hsch.lower i hi))
    rw [Real.rpow_one]
    linarith only [hdim, hn₂]
  obtain ⟨hb, hbs, hbb⟩ := P.record_stage_bounds hn hd hw hp hr (hsch.nonneg i hi) hx hs
  refine ⟨cutoff_nonempty ht hz hz' (hf.tail _ hz).2.1, hb, hR, ?_,
    Real.one_le_rpow hR₁ (hsch.nonneg i hi), hz, hq.le, ?_, hsy, ?_, ?_, ?_⟩
  · linarith only [hdim, hn₂]
  · rw [inv_mul_le_iff₀ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hh := Real.rpow_le_rpow_of_exponent_le hR₁ (hsch.upper i hi)
    rw [Real.rpow_add hR₀, Real.rpow_natCast, Real.rpow_ofNat, mul_comm] at hh
    exact hh
  · exact (Matrix.l2_opNorm_le_frobenius_norm _).trans hhy
  · rw [Real.rpow_add hR₀, Real.rpow_ofNat] at hbs
    exact (Matrix.l2_opNorm_le_frobenius_norm _).trans hbs
  · rw [norm_sub_rev]
    rw [Real.rpow_add hR₀, Real.rpow_ofNat] at hbb
    exact (Matrix.l2_opNorm_le_frobenius_norm _).trans hbb

end Optimlib.DenseSDP
