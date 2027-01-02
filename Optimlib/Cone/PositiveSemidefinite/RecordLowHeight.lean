module

public import Optimlib.Analysis.HeightRange
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
import Optimlib.Cone.PositiveSemidefinite.AdaptiveSubspace
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.DenseSDP

open Finset HeightRange RationalSubspace RecordPrecision SymmetricMatrix
open scoped BigOperators Classical Matrix.Norms.L2Operator

def LowPair {n m : ℕ} (P : DenseSDP n m) (ℓ : ℕ) (B C ξ : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) (Y : SymmetricMatrix (Fin n)) : Prop :=
  let τ := (((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C) ^ horizon m B ξ)⁻¹
  HasLowHeight ((2 : ℝ) ^ ℓ) τ m x ∨ HasLowHeight ((2 : ℝ) ^ ℓ) τ m (coef Y)

private theorem record_tolerances {N r T q : ℕ} (h : Budget N r T q) :
    ((2 : ℝ) ^ q)⁻¹ ≤ (((2 : ℝ) ^ (10 * N)) ^ 160)⁻¹ ∧
    (((2 : ℝ) ^ r) ^ T)⁻¹ ≤ (((2 : ℝ) ^ (10 * N)) ^ 60)⁻¹ := by
  have := h.lower
  have := h.upper
  constructor <;> simp only [← pow_mul] <;>
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two (by omega))

private theorem low_event {Ω ι : Type*} [Fintype ι] {m ℓ : ℕ} {τ δ : ℝ}
    {event : Submodule ℝ (ι → ℝ) → Ω → Prop} {u : Ω} {v : EuclideanSpace ℝ ι}
    (h : HasLowHeight ((2 : ℝ) ^ ℓ) τ m v) (hτ : τ ≤ δ)
    (he : ∀ E, PenalizedMinimizer.distance v E ≤ δ → event E u) :
    LowHeightEvent m (2 ^ ℓ) (1 / 2) event u := by
  obtain ⟨E, hE, hd, hs, hm, hb⟩ := h
  refine ⟨E, hE, hs, hm, ?_, he E ((approximates_iff_distance_le.mp hd).trans hτ)⟩
  rwa [Nat.cast_pow, Nat.cast_ofNat, show (1 - 1 / 2) * (m : ℝ) = m / 2 by ring]

theorem exists_record_low_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] {B C ξ : ℝ} (P : DenseSDP n m),
      2 ≤ n → m < n * (n + 1) / 2 → (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ → Parameters m B C ξ →
      (P.b ≠ 0 →
        (𝔼 u : Draw .full n m ℓ, if
          |sdpPrimalMargin (rowMap (P.sample .full u)) P.rhs| ≤
            ((2 : ℝ) ^ precision m (P.inputBits .full ℓ) B C ξ)⁻¹ ∧
          ∃ x Y, PrimalMarginPair (rowMap (P.sample .full u)) P.rhs x Y ∧ P.LowPair ℓ B C ξ x Y
          then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ) / 4)) ∧
      (¬ P.cost.toMatrix.PosSemidef →
        (𝔼 u : Draw .full n m ℓ, if
          |sdpDualMargin (rowMap (P.sample .full u)) P.cost| ≤
            ((2 : ℝ) ^ precision m (P.inputBits .full ℓ) B C ξ)⁻¹ ∧
          ∃ x Y, DualMarginPair (rowMap (P.sample .full u)) P.cost x Y ∧ P.LowPair ℓ B C ξ x Y
          then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ) / 4)) := by
  obtain ⟨k, h⟩ := SymmetricGrid.exists_adaptive_height_bounds
  refine ⟨2 * ((k : ℝ) + 2) / (1 / 2), by positivity, ?_⟩
  intro n m ℓ _ _ B C ξ P hn hd hw hp
  have hwidth : (n : ℝ) ^ (2 * ((k : ℝ) + 2) / (1 / 2)) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    rwa [Nat.cast_pow, Nat.cast_ofNat]
  have hW : 2 ≤ (2 : ℕ) ^ ℓ := by
    have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
    have hk : 1 ≤ 2 * ((k : ℝ) + 2) / (1 / 2) := by linarith only [Nat.cast_nonneg (α := ℝ) k]
    exact_mod_cast hn'.trans ((Real.self_le_rpow_of_one_le (one_le_two.trans hn') hk).trans hwidth)
  obtain ⟨hD, hnD, hmD, -, ha, hmax, hmin, hgap⟩ := P.full_grid_data_bounds ℓ
  obtain ⟨hpr, hdu⟩ := h (W := 2 ^ ℓ) P.rows hn hd hD hnD hmD ha
  obtain ⟨hε, hτ⟩ := record_tolerances ((P.record_bounds ℓ hp).budget hp)
  have hη : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow : ((2 ^ ℓ : ℕ) : ℝ) ^ (-((1 / 2 : ℝ) * m / 2)) =
      ((2 : ℝ) ^ ℓ) ^ (-(m : ℝ) / 4) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show -((1 / 2 : ℝ) * m / 2) = -(m : ℝ) / 4 by ring]
  rw [← hpow]
  constructor
  · intro hb
    obtain ⟨hx, hy⟩ := hpr P.rhs (hmin hb) hmax
    refine (expect_le_expect fun u _ => ?_).trans
      (hx.expect_either_le_of_width hy hn (NeZero.pos m) hW hη hwidth)
    split
    · rename_i hu
      obtain ⟨hf, x, Y, hxy, hl⟩ := hu
      refine le_of_eq (ite_eq_left ?_).symm
      rcases hl with hl | hl
      · refine .inl (low_event hl hτ fun E hdist => ⟨hf.trans hε, x, hxy.1, hxy.2.1, ?_⟩)
        rwa [hxy.1, inv_one, one_smul]
      · obtain ⟨Z, v, hZ, hv, ht, hr, _, rfl⟩ := hxy.2.2
        exact .inr (low_event hl hτ fun _ hdist => ⟨hf.trans hε, Z, v, hZ, hv, ht, hr, hdist⟩)
    · split <;> simp
  · intro hc
    obtain ⟨hx, hy⟩ := hdu P.cost (hgap hc)
    refine (expect_le_expect fun u _ => ?_).trans
      (hx.expect_either_le_of_width hy hn (NeZero.pos m) hW hη hwidth)
    split
    · rename_i hu
      obtain ⟨hf, x, Y, hxy, hl⟩ := hu
      refine le_of_eq (ite_eq_left ?_).symm
      rcases hl with hl | hl
      · obtain ⟨t, v, ht, hv, hm, _, rfl⟩ := hxy.2.2.2
        exact .inl (low_event hl hτ fun _ hdist => ⟨hf.trans hε, t, v, ht, hv, hm, hdist⟩)
      · exact .inr (low_event hl hτ fun _ hdist =>
          ⟨hf.trans hε, Y, hxy.1, hxy.2.1, hxy.2.2.1, hdist⟩)
    · split <;> simp

end Optimlib.DenseSDP
