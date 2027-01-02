module

public import Optimlib.Analysis.MinorCover
public import Optimlib.Analysis.LabelSchedule
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open Real Module ProfileRecord RationalSubspace RecordPrecision

variable {n m ℓ A : ℕ} {B C ξ : ℝ} (P : DenseSDP n m)

private theorem label_width (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) :
    let W := (2 : ℝ) ^ ℓ
    10 ≤ W ∧ 4 * (m : ℝ) ≤ W ^ (0.001 : ℝ) := by
  intro W
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn'
  have h₄ : 10 ≤ (n : ℝ) ^ 4 := by
    exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hn' 4)
  refine ⟨h₄.trans ((pow_le_pow_right₀ hn₁ (by decide)).trans hw), ?_⟩
  have hm : m ≤ n ^ 2 := hd.le.trans (Nat.div_le_of_le_mul (by nlinarith only [hn]))
  have hpow := rpow_le_rpow (by positivity) hw (by norm_num : (0 : ℝ) ≤ 0.001)
  rw [← rpow_natCast_mul (Nat.cast_nonneg n),
    show ((100000 : ℕ) : ℝ) * 0.001 = ((100 : ℕ) : ℝ) by norm_num, rpow_natCast] at hpow
  refine le_trans ?_ ((pow_le_pow_right₀ hn₁ (by decide : 4 ≤ 100)).trans hpow)
  rw [show 4 = 2 + 2 from rfl, pow_add]
  exact mul_le_mul (by nlinarith only [hn']) (by exact_mod_cast hm) (by positivity) (by positivity)

local notation "W" => (2 : ℝ) ^ ℓ
local notation "N" => inputBits P GridNoise.full ℓ
local notation "R" => (2 : ℝ) ^ bits m N C

private theorem label_precision [NeZero m] (hd : m < n * (n + 1) / 2)
    (hp : Parameters m B C ξ) : (W) ^ m ≤ R := by
  have hm := NeZero.pos m
  have hb := P.record_bounds ℓ hp
  have hN : m * (n * (n + 1) / 2) * ℓ ≤ N := by rw [inputBits_full]; omega
  have hs : 3 * (N : ℝ) / m ≤ (bits m N C : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) hb.bits_lower
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base) (Nat.cast_nonneg _)
  rw [← pow_mul, Nat.mul_comm ℓ]
  exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_right ℓ (by omega)).trans
      (scale_bits_le hm hs hN))

theorem exists_record_minor_cover :
    ∃ c : ℝ, 0 < c ∧ ∀ {n m ℓ e : ℕ} [NeZero m] (P : DenseSDP n m) {B C ξ : ℝ},
      2 ≤ n → m < n * (n + 1) / 2 → (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ →
      Parameters m B C ξ → e ∈ Finset.Ico 1 m →
      ∃ S : Finset (Matrix (Fin e) (Fin e) ℤ),
        (S.card : ℝ) ≤ c * ((2 : ℝ) ^ ℓ) ^ (4 * (e : ℝ) * (ξ * m)) ∧
        MinorCover e ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C) (ξ * m) S := by
  obtain ⟨c, hc, h⟩ := exists_minor_cover
  refine ⟨c, hc, ?_⟩
  intro n m ℓ e _ P B C ξ hn hd hw hp he
  obtain ⟨hW, hsmall⟩ := label_width hn hd hw
  exact h he (by linarith only [hW]) hsmall (by linarith only [hp.cost])
    (mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)) (P.label_precision (ℓ := ℓ) hd hp)

theorem record_labelSchedule [NeZero m] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {v : EuclideanSpace ℝ ι} {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ}
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hp : Parameters m B C ξ)
    (h : Scheduled W R B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hf : ∀ t, F t ≤ ApproximationProfile.F W R v t) (b : Basis κ ℤ (integerLattice E)) :
    ∀ θ : κ → ℝ, ‖v - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ (R ^ (A - 1))⁻¹ →
      LabelSchedule W R B (log (log m)) (exponent m) A F b θ := by
  obtain ⟨hW, hsmall⟩ := label_width hn hd hw
  have hW₁ : 1 < W := by linarith only [hW]
  exact h.labelSchedule (NeZero.pos m)
    (mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m))
    (zero_lt_one.trans (P.record_bounds ℓ hp).exponent_gt_one)
    (hsmall.trans (rpow_le_rpow_of_exponent_le hW₁.le (by norm_num))) hW
    (P.label_precision (ℓ := ℓ) hd hp) hf b

theorem record_labels [NeZero m] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {v : EuclideanSpace ℝ ι} {E : Submodule ℝ (ι → ℝ)} {F G : ℕ → ℝ}
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hp : Parameters m B C ξ)
    (h : Scheduled W R B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) A F G v E)
    (hf : ∀ t, F t ≤ ApproximationProfile.F W R v t) (b : Basis κ ℤ (integerLattice E)) :
    ∃ (p : κ → ι) (Q : Finset (κ → ℤ)),
      (Matrix.of fun i j => (b i).val (p j)).det ≠ 0 ∧ (∀ q, q ∈ Q ↔ IsLabel b p q) ∧
      (∀ k : ι, (fun i => (b i).val k) ∈ Q) ∧ 3 ≤ Q.card ∧
      logb W Q.card ≤ PenalizedMinimizer.cost W E - 0.029 * finrank ℝ E ∧
      ∀ θ : κ → ℝ, ‖v - WithLp.toLp 2 (∑ i, θ i • integerPoint (b i).val)‖ ≤ (R ^ (A - 1))⁻¹ →
        LabelSchedule W R B (log (log m)) (exponent m) A F b θ := by
  have hm := NeZero.pos m
  obtain ⟨hW, hsmall⟩ := label_width hn hd hw
  have hW₁ : 1 < W := by linarith only [hW]
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have h₃ : 3 ≤ (W) ^ (0.001 : ℝ) := by linarith only [hm', hsmall]
  obtain ⟨p, Q, hdet, hQ, hcols, hcard, hlog⟩ := exists_alphabet h.choice.1.1 h.rank_pos b hW₁ h₃
  exact ⟨p, Q, hdet, hQ, hcols, hcard, hlog, P.record_labelSchedule hn hd hw hp h hf b⟩

end Optimlib.DenseSDP
