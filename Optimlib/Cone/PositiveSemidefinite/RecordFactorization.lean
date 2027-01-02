module

public import Optimlib.Analysis.SharedFactorization
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open SharedMeasurements RecordPrecision

variable {n m ℓ L : ℕ} {B C ξ : ℝ} [NeZero m] (P : DenseSDP n m)

local notation "R" => (2 : ℝ) ^ bits m (inputBits P GridNoise.full ℓ) C

theorem factor_scale (hn : 2 ≤ n) (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ)
    (hp : Parameters m B C ξ) : (n : ℝ) ^ (40 * n ^ 2) ≤ R := by
  let d := n * (n + 1) / 2
  have hN : m * d * ℓ ≤ P.inputBits .full ℓ := by rw [inputBits_full]; unfold d; omega
  have hr : 3 * (P.inputBits .full ℓ : ℝ) / m ≤ (bits m (P.inputBits .full ℓ) C : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) (P.record_bounds ℓ hp).bits_lower
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base) (Nat.cast_nonneg _)
  have hd : n ^ 2 ≤ 2 * d := by
    unfold d
    rw [sq, Nat.mul_add, Nat.mul_one]
    omega
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  calc
    _ ≤ (n : ℝ) ^ (100000 * (3 * d)) := pow_le_pow_right₀ hn' (by omega)
    _ ≤ ((2 : ℝ) ^ ℓ) ^ (3 * d) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hw _
    _ ≤ R := by
      rw [← pow_mul, Nat.mul_comm ℓ]
      exact pow_le_pow_right₀ one_le_two (scale_bits_le (NeZero.pos m) hr hN)

theorem exists_record_factorization {Ω : Type*} (hn : 400 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hL : (L : ℝ) ≤ 150 * Real.log m) {r : ℕ} (hr : 1 ≤ r)
    (S : Finset Ω) {A : Ω → Fin L → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ w ∈ S, ∀ i, (A w i).PosDef) :
    ∃ (G : Matrix (Fin n) (Fin n) ℝ) (T : Finset Ω), IsUnit G ∧ ∃ hT : T ⊆ S,
      S.card ≤ 2 * T.card ∧ ∀ w, ∀ h : w ∈ T, ∀ i, IsFactorization (hA w (hT h) i) G ((R) ^ r) := by
  classical
  have hn' : 2 ≤ n := by omega
  have hmn : m ≤ n ^ 2 := hd.le.trans (Nat.div_le_of_le_mul (by nlinarith))
  have hg : Fintype.card (Fin L) * (n + 1) + 1 ≤ n ^ 3 := by
    rw [Fintype.card_fin]
    exact flag_budget hn (NeZero.pos m) hmn hL
  let D (w : Ω) (i : Fin L) := if w ∈ S then A w i else 1
  have hD (w i) : (D w i).PosDef := by
    unfold D
    split
    · exact hA _ ‹_› _
    exact Matrix.PosDef.one
  have hR := (P.factor_scale hn' hw hp).trans (le_self_pow₀
    (one_le_pow₀ one_le_two) (show r ≠ 0 by omega))
  obtain ⟨G, T, hu, ht, hc, hf⟩ := exists_factorization hn' S hD hg hR
  refine ⟨G, T, hu, ht, hc, fun w h i => ?_⟩
  simpa only [D, ite_eq_left (ht h)] using hf w h i

end Optimlib.DenseSDP
