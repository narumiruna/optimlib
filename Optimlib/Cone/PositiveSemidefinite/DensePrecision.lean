module

public import Optimlib.Cone.PositiveSemidefinite.DenseInput
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

open Finset Real
open scoped BigOperators

namespace Optimlib.DenseSDP

variable {n m ℓ q q' : ℕ} [NeZero n] {P : DenseSDP n m} {c : ℝ}

def MarginBound (P : DenseSDP n m) (ℓ q : ℕ) (c : ℝ) : Prop :=
  (P.b ≠ 0 → (𝔼 u : Draw .full n m ℓ, if |sdpPrimalMargin (rowMap (P.sample .full u)) P.rhs| ≤
    ((2 : ℝ) ^ q)⁻¹ then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-c * m)) ∧
  (¬ P.cost.toMatrix.PosSemidef → (𝔼 u : Draw .full n m ℓ, if
    |sdpDualMargin (rowMap (P.sample .full u)) P.cost| ≤ ((2 : ℝ) ^ q)⁻¹
    then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-c * m))

theorem MarginBound.mono (h : P.MarginBound ℓ q c) (hq : q ≤ q') : P.MarginBound ℓ q' c := by
  have hε : ((2 : ℝ) ^ q')⁻¹ ≤ ((2 : ℝ) ^ q)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two hq)
  have hle (x : ℝ) : (if |x| ≤ ((2 : ℝ) ^ q')⁻¹ then (1 : ℝ) else 0) ≤
      if |x| ≤ ((2 : ℝ) ^ q)⁻¹ then 1 else 0 := by
    split
    · rename_i hx
      rw [ite_eq_left (hx.trans hε)]
    · split <;> simp
  exact ⟨fun hb => (expect_le_expect fun _ _ => hle _).trans (h.1 hb),
    fun hc => (expect_le_expect fun _ _ => hle _).trans (h.2 hc)⟩

def SufficientPrecision (rate : ℝ → ℝ) : Prop :=
  ∃ (c C₀ C₁ : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < m₀ ∧
    ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m), m₀ ≤ m → m < n * (n + 1) / 2 →
      (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ → P.MarginBound ℓ ⌈C₁ * ((P.inputBits .full ℓ : ℝ) * rate m)⌉₊ c

theorem SufficientPrecision.mono {f g : ℝ → ℝ} (h : SufficientPrecision f)
    {a M : ℝ} (ha : 0 < a) (hle : ∀ x : ℝ, M ≤ x → f x ≤ a * g x) :
    SufficientPrecision g := by
  obtain ⟨c, C₀, C₁, m₀, hc, h₀, h₁, hm₀, h⟩ := h
  refine ⟨c, C₀, C₁ * a, max m₀ ⌈M⌉₊, hc, h₀, by positivity, by positivity, ?_⟩
  intro n m ℓ _ _ P hm hd hw
  obtain ⟨hm₁, hm₂⟩ := max_le_iff.mp hm
  apply (h P hm₁ hd hw).mono
  apply Nat.ceil_mono
  rw [mul_assoc C₁ a, mul_left_comm a]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hle m (Nat.ceil_le.mp hm₂))
    (Nat.cast_nonneg _)) h₁.le

theorem SufficientPrecision.log_power (h : SufficientPrecision log) {η : ℝ} (hη : 0 ≤ η) :
    SufficientPrecision (fun x => (log x) ^ (1 + η)) := by
  apply h.mono (M := exp 1) zero_lt_one
  intro x hx
  rw [one_mul]
  exact self_le_rpow_of_one_le ((le_log_iff_exp_le ((exp_pos _).trans_le hx)).mpr hx)
    (le_add_of_nonneg_right hη)

theorem SufficientPrecision.power (h : SufficientPrecision log) {δ : ℝ} (hδ : 0 < δ) :
    SufficientPrecision (fun x => x ^ δ) := by
  apply h.mono (M := 0) (inv_pos.mpr hδ)
  intro x hx
  rw [← div_eq_inv_mul]
  exact log_le_rpow_div hx hδ

end Optimlib.DenseSDP
