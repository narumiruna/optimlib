module

public import Optimlib.Cone.PositiveSemidefinite.RecordFactorization
public import Optimlib.Cone.PositiveSemidefinite.RecordSlack

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open RecordPrecision SharedMeasurements

variable {n m ℓ L r : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m)

local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "S" => SymmetricMatrix (Fin n)
local notation "N" => inputBits P GridNoise.full ℓ
local notation "r₀" => bits m N C

omit [NeZero n] in
private theorem stage_scale (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ) (hr : 1 ≤ r) :
    let R := (2 : ℝ) ^ (r₀ * r)
    0 < r₀ * r ∧ (2 : ℝ) ^ ℓ ≤ R ∧ 2 * (m : ℝ) * n ≤ R ∧ 2 * (n : ℝ) ≤ R := by
  let d := n * (n + 1) / 2
  have hN : m * d * ℓ ≤ N := by rw [inputBits_full]; unfold d; omega
  have ha : 3 * (N : ℝ) / m ≤ (r₀ : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) (P.record_bounds ℓ hp).bits_lower
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base) (Nat.cast_nonneg _)
  have h₁ : 1 ≤ 3 * d := by unfold d; omega
  have hℓ : ℓ ≤ r₀ * r := (Nat.le_mul_of_pos_left _ h₁).trans
    ((scale_bits_le (NeZero.pos m) ha hN).trans (Nat.le_mul_of_pos_right _ hr))
  have hn₂ : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₁ := one_le_two.trans hn₂
  have hw' : (2 : ℝ) ^ ℓ ≤ 2 ^ (r₀ * r) := pow_le_pow_right₀ one_le_two hℓ
  have hm : (m : ℝ) ≤ n ^ 2 := by
    exact_mod_cast (hd.le.trans (Nat.div_le_of_le_mul (by nlinarith)) : m ≤ n ^ 2)
  have hh : 2 * (m : ℝ) * n ≤ 2 ^ (r₀ * r) := calc
    _ ≤ (n : ℝ) * n ^ 2 * n := by gcongr
    _ = (n : ℝ) ^ 4 := by ring
    _ ≤ (n : ℝ) ^ 100000 := pow_le_pow_right₀ hn₁ (by decide)
    _ ≤ _ := hw.trans hw'
  have hm₁ : 1 ≤ (m : ℝ) := by exact_mod_cast NeZero.pos m
  refine ⟨?_, hw', hh, le_trans ?_ hh⟩
  · by_contra! h
    rw [Nat.eq_zero_of_le_zero h, pow_zero] at hh
    nlinarith [mul_le_mul_of_nonneg_right hm₁ (Nat.cast_nonneg n : 0 ≤ (n : ℝ))]
  · gcongr
    exact le_mul_of_one_le_right zero_le_two hm₁

theorem record_stage_bounds (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ) (hr : 1 ≤ r)
    {g t : ℝ} {u : Draw .full n m ℓ} {x : V} {Y : S} (hg : 0 ≤ g)
    (hx : ‖x.ofLp‖ = 1) (hs : P.SlackBounds u x Y t r₀ (horizon m B ξ)) :
    let R := ((2 : ℝ) ^ r₀) ^ r
    let M := P.stageMatrix (r₀ * r) g t x
    M.toMatrix.PosDef ∧ ‖M - P.slack u t x‖ ≤ R ^ (g + 6) ∧
      ‖M - P.stageMatrix (r₀ * r) 0 t x‖ ≤ R ^ (g + 7) := by
  obtain ⟨ha, hw', hmn, hn'⟩ := P.stage_scale hn hd hw hp hr
  have h₁ := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)
    (n := r₀)) (n := horizon m B ξ))
  simpa only [pow_mul] using P.stage_bounds ha hw' hmn hn' hg hx.le u t
    ((neg_le_neg h₁).trans hs.lower)

theorem exists_stage_factorization {Ω : Type*} (hn : 400 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hL : (L : ℝ) ≤ 150 * Real.log m) (hr : 1 ≤ r) (s : Finset Ω)
    {u : Ω → Draw .full n m ℓ} {x : Ω → V} {Y : Ω → S} {t : Ω → ℝ} {g : Ω → Fin L → ℝ}
    (hg : ∀ w ∈ s, ∀ i, 0 ≤ g w i) (hx : ∀ w ∈ s, ‖(x w).ofLp‖ = 1)
    (hs : ∀ w ∈ s, P.SlackBounds (u w) (x w) (Y w) (t w) r₀ (horizon m B ξ)) :
    ∃ (G : Matrix (Fin n) (Fin n) ℝ) (T : Finset Ω), IsUnit G ∧ T ⊆ s ∧
      s.card ≤ 2 * T.card ∧ ∀ w ∈ T, ∀ i, ∃ h :
        (P.stageMatrix (r₀ * r) (g w i) (t w) (x w)).toMatrix.PosDef,
          IsFactorization h G (((2 : ℝ) ^ r₀) ^ r) := by
  let M (w : Ω) (i : Fin L) := (P.stageMatrix (r₀ * r) (g w i) (t w) (x w)).toMatrix
  have hM (w) (h : w ∈ s) (i) : (M w i).PosDef :=
    (P.record_stage_bounds (by omega) hd hw hp hr (hg w h i) (hx w h) (hs w h)).1
  obtain ⟨G, T, hu, ht, hc, hf⟩ := P.exists_record_factorization hn hd hw hp hL hr s (A := M) hM
  exact ⟨G, T, hu, ht, hc, fun w h i => ⟨hM w (ht h) i, hf w h i⟩⟩

end Optimlib.DenseSDP
