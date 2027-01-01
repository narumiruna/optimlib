module

public import Optimlib.Cone.PositiveSemidefinite.DiagonalFit
public import Optimlib.Cone.PositiveSemidefinite.DiagonalPrediction
public import Optimlib.Cone.PositiveSemidefinite.MarginProduct
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Finset Module
open scoped RealInnerProductSpace Matrix.Norms.L2Operator BigOperators

noncomputable section

namespace Optimlib.SymmetricGrid

open SymmetricMatrix

variable {n m s W : ℕ} {B : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "U" => SymmetricGrid n m W
local notation "Q" => Sym2 (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)

def NearMatrix (base : Fin m → S) (b : Fin m → ℝ)
    (B : ℝ) (E : Submodule ℝ (Q → ℝ)) (u : U) : Prop :=
  ∃ (Y : S) (v : ℝ), Y.toMatrix.trace = 1 ∧
    ∑ i, |⟪perturb base u i, Y⟫ - v * b i| ≤ 4 * B ^ 2 * (B ^ 160)⁻¹ ∧
    PenalizedMinimizer.distance (coef Y) E ≤ (B ^ 60)⁻¹

theorem expect_le_of_near_matrix [NeZero W] (base : Fin m → S) (b : Fin m → ℝ)
    (E : Submodule ℝ (Q → ℝ)) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hm : m ≤ n ^ 2)
    (hB : 16 ≤ B) (hnB : (n : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (bad : U → Prop) [DecidablePred bad]
    (hw : ∀ u, bad u → NearMatrix base b B E u) :
    (𝔼 u, if bad u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (11 * m) / (W : ℝ) ^ (m - s) := by
  let : NeZero n := ⟨by omega⟩
  apply expect_le_of_diagonal_fits base b E he hn hs hsm hm bad
  intro u hu
  obtain ⟨Y, v, ht, hr, hdist⟩ := hw u hu
  exact exists_diagonal_fit (b := b) (u := v) hB (by rwa [Fintype.card_fin]) (ha u)
    ht hr (HeightRange.approximates_iff_distance_le.mpr hdist)

def PrimalMatrixEvent [NeZero n] (base : Fin m → S) (b : V)
    (B : ℝ) (E : Submodule ℝ (Q → ℝ)) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpPrimalMargin A b| ≤ (B ^ 160)⁻¹ ∧
    ∃ (Y : S) (v : ℝ), Y.toMatrix.PosSemidef ∧ 0 ≤ v ∧ ⟪(1 : S), Y⟫ + v = 1 ∧
      ∑ i, |A Y i - v * b i| = max (sdpPrimalMargin A b) 0 ∧
      PenalizedMinimizer.distance (coef (⟪(1 : S), Y⟫⁻¹ • Y)) E ≤ (B ^ 60)⁻¹

def DualMatrixEvent [NeZero n] (base : Fin m → S) (c : S)
    (B : ℝ) (E : Submodule ℝ (Q → ℝ)) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpDualMargin A c| ≤ (B ^ 160)⁻¹ ∧
    ∃ Y : S, Y.toMatrix.PosSemidef ∧ ⟪(1 : S), Y⟫ = 1 ∧
      max ⟪c, Y⟫ 0 + ∑ i, |A Y i| = max (sdpDualMargin A c) 0 ∧
      PenalizedMinimizer.distance (coef Y) E ≤ (B ^ 60)⁻¹

variable [NeZero n] {base : Fin m → SymmetricMatrix (Fin n)}
  {E : Submodule ℝ (Sym2 (Fin n) → ℝ)}

theorem PrimalMatrixEvent.witness {b : V} {u : U}
    (hu : PrimalMatrixEvent base b B E u) (hB : 16 ≤ B)
    (ha : ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) (hb : B⁻¹ ≤ ‖b.ofLp‖) :
    NearMatrix base b.ofLp B E u := by
  obtain ⟨hf, Y, v, hY, hv, htr, hr, he⟩ := hu
  have hB' : 1 ≤ B := by linarith
  have hε : 0 ≤ (B ^ 160)⁻¹ := by positivity
  have hB0 : 0 < B := by linarith only [hB]
  have hε' : (B ^ 160)⁻¹ ≤ 1 / (2 * B) := by
    rw [one_div]
    exact inv_anti₀ (by positivity)
      ((show 2 * B ≤ B ^ 2 by nlinarith only [hB]).trans (pow_le_pow_right₀ hB' (by decide)))
  have hr' := hr.le.trans (max_le ((le_abs_self _).trans hf) hε)
  have hν := sdpPrimalMargin_trace_lower_bound (A := rowMap (perturb base u)) (b := b) hB' hε'
    (fun _ h => sum_abs_le_mul_trace_of_opNorm_sum_le ha h) hb hY hv htr hr'
  have hν' : 0 < ⟪(1 : S), Y⟫ := lt_of_lt_of_le (by positivity) hν
  refine ⟨⟪(1 : S), Y⟫⁻¹ • Y, ⟪(1 : S), Y⟫⁻¹ * v, ?_,
    sdpMargin_normalized_residual_le (A := rowMap (perturb base u)) (b := b) (B := B)
      (by positivity) hε hν hr', he⟩
  have ht : Y.toMatrix.trace = ⟪(1 : S), Y⟫ := by rw [inner_eq_trace, toMatrix_one, Matrix.one_mul]
  rw [toMatrix_smul, Matrix.trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ hν'.ne']

theorem DualMatrixEvent.witness {c : S} {u : U}
    (hu : DualMatrixEvent base c B E u) (hB : 16 ≤ B) :
    NearMatrix base 0 B E u := by
  obtain ⟨hf, Y, _, ht, hr, he⟩ := hu
  have hε : 0 ≤ (B ^ 160)⁻¹ := by positivity
  have hr' := hr.le.trans (max_le ((le_abs_self _).trans hf) hε)
  refine ⟨Y, 0, ?_, ?_, he⟩
  · rwa [inner_eq_trace, toMatrix_one, Matrix.one_mul] at ht
  · simp only [zero_mul, sub_zero]
    exact ((le_add_of_nonneg_left (le_max_right _ _)).trans hr').trans
      (le_mul_of_one_le_left hε (by nlinarith only [hB]))

variable [NeZero W]

theorem primal_matrix_event_le (b : V) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hm : m ≤ n ^ 2)
    (hB : 16 ≤ B) (hnB : (n : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) [DecidablePred (PrimalMatrixEvent base b B E (W := W))] :
    (𝔼 u : U, if PrimalMatrixEvent base b B E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (11 * m) / (W : ℝ) ^ (m - s) :=
  expect_le_of_near_matrix base b.ofLp E he hn hs hsm hm hB hnB ha
    (PrimalMatrixEvent base b B E) (fun u h => h.witness hB (ha u) hb)

theorem dual_matrix_event_le (c : S) (he : finrank ℝ E = s)
    (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m) (hm : m ≤ n ^ 2)
    (hB : 16 ≤ B) (hnB : (n : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    [DecidablePred (DualMatrixEvent base c B E (W := W))] :
    (𝔼 u : U, if DualMatrixEvent base c B E u then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (11 * m) / (W : ℝ) ^ (m - s) :=
  expect_le_of_near_matrix base 0 E he hn hs hsm hm hB hnB ha
    (DualMatrixEvent base c B E) (fun _ h => h.witness hB)

end Optimlib.SymmetricGrid
