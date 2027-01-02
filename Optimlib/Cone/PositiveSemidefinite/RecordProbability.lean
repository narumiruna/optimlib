module

public import Optimlib.Analysis.RecordUnion
public import Optimlib.Cone.PositiveSemidefinite.DensePrecision
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
import Optimlib.Cone.PositiveSemidefinite.RecordHighCost

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open RecordPrecision SymmetricMatrix Real

variable {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m) {B C ξ a : ℝ}

def RecordEstimates (ℓ : ℕ) (B C ξ a : ℝ) : Prop :=
  let W := (2 : ℝ) ^ ℓ
  let R := (2 : ℝ) ^ bits m (P.inputBits .full ℓ) C
  let ε := ((2 : ℝ) ^ precision m (P.inputBits .full ℓ) B C ξ)⁻¹
  let τ := (R ^ horizon m B ξ)⁻¹
  (P.b ≠ 0 → Estimates n m W R B C ξ a fun (u : Draw .full n m ℓ) x y =>
    let A := rowMap (P.sample .full u)
    |sdpPrimalMargin A P.rhs| ≤ ε ∧ PrimalMarginPair A P.rhs x (coef.symm y) ∧
      ∃ v : ℝ, 0 ≤ v ∧ ∑ i, |A (coef.symm y) i - v * P.rhs i| ≤ τ) ∧
  (¬ P.cost.toMatrix.PosSemidef → Estimates n m W R B C ξ a fun (u : Draw .full n m ℓ) x y =>
    let A := rowMap (P.sample .full u)
    |sdpDualMargin A P.cost| ≤ ε ∧ DualMarginPair A P.cost x (coef.symm y) ∧
      ∑ i, |A (coef.symm y) i| ≤ τ)

local notation "W" => (2 : ℝ) ^ ℓ
local notation "N" => inputBits P GridNoise.full ℓ
local notation "ε" => ((2 : ℝ) ^ precision m N B C ξ)⁻¹
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)

theorem marginBound_of_estimates (h : P.RecordEstimates ℓ B C ξ a) (hp : Parameters m B C ξ)
    (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W) (hB : B ≤ m)
    (hK : 4 ≤ ξ * m) (ha : 0 ≤ a) (hwa : (n : ℝ) ^ (1000 * (a + 3)) ≤ W)
    (hx : (a + 3) * ξ ≤ 0.004) (hb : (a + 3) / (C * B) ≤ 0.004) :
    P.MarginBound ℓ (precision m N B C ξ) (ξ / 4) := by
  constructor
  · intro hne
    refine (h.1 hne).expect_le hp hn hd hw hB hK ha hwa hx hb
      ?_ (fun u => |sdpPrimalMargin A[u] P.rhs| ≤ ε) ?_
    · apply P.record_high_le hn hd hw hp
      exact .inl ⟨hne, fun _ _ _ hu => ⟨hu.1, hu.2.1⟩⟩
    intro u hu
    obtain ⟨x, Y, hpair, hcases, hr⟩ := P.primal_record hn hd hw hp hne u hu
    refine ⟨x, coef Y, ?_, hcases⟩
    simpa only [LinearEquiv.symm_apply_apply] using And.intro hu (And.intro hpair hr)
  · intro hneg
    refine (h.2 hneg).expect_le hp hn hd hw hB hK ha hwa hx hb
      ?_ (fun u => |sdpDualMargin A[u] P.cost| ≤ ε) ?_
    · apply P.record_high_le hn hd hw hp
      exact .inr ⟨hneg, fun _ _ _ hu => ⟨hu.1, hu.2.1⟩⟩
    intro u hu
    obtain ⟨x, Y, hpair, hcases, hr⟩ := P.dual_record hn hd hw hp hneg u hu
    refine ⟨x, coef Y, ?_, hcases⟩
    simpa only [LinearEquiv.symm_apply_apply] using And.intro hu (And.intro hpair hr)

theorem sufficientPrecision_of_estimates {C₀ : ℝ} {m₀ : ℕ}
    (ha : 0 ≤ a) (hB : 1000000000000000 ≤ B) (hC : 1 ≤ C)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 0.001) (hx : (a + 3) * ξ ≤ 0.004) (hb : (a + 3) / (C * B) ≤ 0.004)
    (h : ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m), 2 ≤ n → m₀ ≤ m →
      m < n * (n + 1) / 2 → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ → Parameters m B C ξ →
      P.RecordEstimates ℓ B C ξ a) : SufficientPrecision log := by
  obtain ⟨M, hp⟩ := exists_parameters hB hC hξ hξ'
  have hB₀ : 0 < B := by linarith only [hB]
  refine ⟨ξ / 4, max 100000 (max C₀ (1000 * (a + 3))), 128 * B * C * ξ,
    max (max m₀ M) ⌈max B (4 / ξ)⌉₊, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro n m ℓ _ _ P hm hd hw
  have hn : 2 ≤ n := by
    have := NeZero.pos m
    by_contra! hlt
    interval_cases n <;> norm_num at hd
    omega
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  obtain ⟨hM, hsize⟩ := max_le_iff.mp hm
  obtain ⟨hm₀, hm'⟩ := max_le_iff.mp hM
  obtain ⟨hBm, hK⟩ := max_le_iff.mp (Nat.ceil_le.mp hsize)
  have width {z : ℝ} (hz : z ≤ max 100000 (max C₀ (1000 * (a + 3)))) :=
    (rpow_le_rpow_of_exponent_le hn₁ hz).trans hw
  have hw₀ := width ((le_max_left _ _).trans (le_max_right _ _))
  have hwa := width ((le_max_right _ _).trans (le_max_right _ _))
  have hw' : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ := by
    rw [← rpow_natCast, Nat.cast_ofNat]
    exact width (le_max_left _ _)
  exact P.marginBound_of_estimates (h P hn hm₀ hd hw₀ (hp m hm')) (hp m hm') hn hd hw' hBm
    ((div_le_iff₀' hξ).mp hK) ha hwa hx hb

end Optimlib.DenseSDP
