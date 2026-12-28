/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.PowerPenalty
public import Optimlib.Analysis.PenaltyScale
public import Optimlib.Cone.SecondOrder.Projection

/-!
# A uniform error bound for exact power penalty solutions

Equation (16) of Nguyen, Alcantara, Hao and Chen (2025, pp. 48–49) has a
constant independent of the penalty parameter. We use the monotonicity of
smoothing values used in the proof, not the impossible derivative condition
printed in Assumption 2.1(b). This module bounds exact solutions but
does not prove their existence.
-/

public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {φ : ℝ → ℝ → ℝ} {α μ σ ξ ρ : ℝ}

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

/-- An antitone smoothing and the negative part attain their largest
spectral value at the smaller eigenvalue. -/
private theorem norm_spectral_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (g : ℝ → ℝ) (x : WithLp 2 (ℝ × H)) {r : ℝ}
    (h : ∀ t ≥ socLambdaMin x, 0 ≤ g t ∧ g t ≤ r) : ‖socSpectralMap g x‖ ≤ r := by
  obtain ⟨hl, hu⟩ := h _ le_rfl
  obtain ⟨hl', hu'⟩ := h _ (socLambdaMin_le_socLambdaMax x)
  apply le_of_sq_le_sq _ (hl.trans hu)
  rw [← real_inner_self_eq_norm_sq, ← socJordanProduct_fst]
  change (socSquare (socSpectralMap g x)).fst ≤ _
  rw [← socSpectralMap_sq, socSpectralMap_comp, socSpectralMap, socFrame_linear_combination]
  change (g (socLambdaMin x) ^ 2 + g (socLambdaMax x) ^ 2) / 2 ≤ _
  linarith only [pow_le_pow_left₀ hl hu 2, pow_le_pow_left₀ hl' hu' 2]

/-- Proposition 3.4, equation (15), and the block pairing estimate for (16).
One constant works for every block and every penalty. Only the threshold
for the smoothing parameter may depend on the penalty. -/
theorem exists_powerPenalty_block_bounds [∀ i, FiniteDimensional ℝ (E i)] {F : X → X}
    (hφ : IsNegSmoothing φ) (ha : ∀ μ, 0 < μ → Antitone (φ μ)) (hF : Continuous F)
    (hp : UniformBlockP F ρ ξ) (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℝ} {x : X}, 0 < μ → 0 < α → μ ≤ δ α → IsPowerPenaltySolution φ F μ α σ x →
        ∀ i, ‖socSpectralMap (φ μ) (x i)‖ ≤ C / α ^ (1 / σ) ∧
          ‖socNegPart (x i)‖ ≤ C / α ^ (1 / σ) ∧ ⟪x i, F x i⟫ ≤ 1 / α ^ (1 / σ) := by
  obtain ⟨M, hM, bound⟩ := exists_powerPenalty_bound hφ hF hp hρ hξ hσ
  obtain ⟨R, hR, scale⟩ := exists_penalty_scale hφ hσ hM
  let δ := fun a : ℝ => if h : 0 < a then (scale a h).choose else 0
  refine ⟨max R ((2 * M) ^ (1 / σ)), by positivity, δ, ?_, ?_⟩
  · intro a h
    simpa [δ, h] using (scale a h).choose_spec.1
  intro μ α x hμ hα hδ hx i
  rw [show δ α = (scale α hα).choose from dite_eq_left hα] at hδ
  obtain ⟨hsmall, hzero, hneg⟩ := (scale α hα).choose_spec.2 μ hμ hδ
  obtain ⟨hxM, hFxM⟩ := bound hx (ha μ hμ) hμ hα hsmall
  refine ⟨norm_spectral_le _ _ ?_, norm_spectral_le (fun t => max (-t) 0) _ ?_, ?_⟩
  · intro t ht
    refine ⟨(hφ.positive μ hμ _).le, (ha μ hμ ht).trans ?_⟩
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← Real.div_rpow (by positivity) hα.le, one_div,
      Real.le_rpow_inv_iff_of_pos (hφ.positive μ hμ _).le (by positivity) hσ,
      le_div_iff₀' hα]
    exact (hx.min_le hφ hμ hα i).trans (mul_le_mul_of_nonneg_left hFxM two_pos.le)
  · have hshift := hx.shift_mem hφ (ha μ hμ) hμ hα hσ
      ((mul_le_mul_of_nonneg_left hFxM two_pos.le).trans_lt hneg) i
    intro t ht
    refine ⟨le_max_right _ _, max_le (le_trans ?_
      (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))) (by positivity)⟩
    simp [socUnit] at hshift
    unfold socLambdaMin at ht
    rw [one_div]
    linarith only [ht, hshift]
  · exact (hx.inner_le hφ (ha μ hμ) hμ hα hσ i).trans
      ((mul_le_mul_of_nonneg_right hxM
        (mul_nonneg hα.le (Real.rpow_nonneg (hφ.positive μ hμ 0).le σ))).trans hzero)

/-- The negative part controls the only mixed term of uncertain sign. -/
private theorem inner_sub_le_of_negPart {F : X → X} {p x : X} {i : ι} {r : ℝ}
    (hs : (p i, F p i) ∈ socComplementaritySet (E i)) (hneg : ‖socNegPart (x i)‖ ≤ r)
    (hFx : F x i ∈ secondOrderCone (E i)) :
    ⟪p i - x i, F p i - F x i⟫ ≤ ⟪x i, F x i⟫ + r * ‖F p‖ := by
  have hz : ⟪p i, F p i⟫ = 0 := hs.2.2
  have h0 := (mem_secondOrderCone_iff_inner_nonneg (E i) (p i)).mp hs.1 _ hFx
  have h1 := (mem_secondOrderCone_iff_inner_nonneg (E i) _).mp
    (socPosPart_mem (x i)) (F p i) hs.2.1
  have hu : ⟪socNegPart (x i), F p i⟫ ≤ r * ‖F p‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul hneg (PiLp.norm_apply_le _ i)
      (norm_nonneg _) ((norm_nonneg _).trans hneg))
  rw [sub_eq_iff_eq_add.mp (socPosPart_sub_socNegPart (x i))] at h1
  rw [inner_add_left] at h1
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hz]
  linarith only [h0, h1, hu]

/-- Theorem 3.5 with explicit quantifier order. The witness block may depend on
`p` and `x`; a fixed block suffices by `UniformFixedBlockP.uniformBlockP`. -/
theorem exists_powerPenalty_rate [∀ i, FiniteDimensional ℝ (E i)] {F : X → X} {p : X}
    (hφ : IsNegSmoothing φ) (ha : ∀ μ, 0 < μ → Antitone (φ μ)) (hF : Continuous F)
    (hp : UniformBlockP F ρ ξ) (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ)
    (hs : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i)) :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℝ} {x : X}, 0 < μ → 0 < α → μ ≤ δ α → IsPowerPenaltySolution φ F μ α σ x →
        ‖p - x‖ ≤ C / α ^ (1 / (ξ * σ)) := by
  obtain ⟨R, hR, δ, hδ, bound⟩ := exists_powerPenalty_block_bounds hφ ha hF hp hρ hξ hσ
  refine ⟨((1 + R * ‖F p‖) / ρ) ^ (1 / ξ), by positivity, δ, hδ, ?_⟩
  intro μ α x hμ hα hsmall hx
  obtain ⟨i, hi⟩ := hp p x
  obtain ⟨_, hneg, hpair⟩ := bound hμ hα hsmall hx i
  apply le_powerPenalty_rate (norm_nonneg _) (by positivity) hρ hξ hσ hα
  refine hi.trans ((inner_sub_le_of_negPart (hs i) hneg
    (hx.mem hφ hμ hα i)).trans ?_)
  rw [add_div, div_mul_eq_mul_div]
  exact add_le_add_left hpair _

/-- Apply the bound along any sequence of exact solves in its parameter range.
No assertion about the parameter update of Algorithm 1 is needed. -/
theorem tendsto_of_powerPenalty_rate {H : Type*} [NormedAddCommGroup H]
    {p : H} {x : ℕ → H} {a : ℕ → ℝ} {C : ℝ}
    (hξ : 1 < ξ) (hσ : 0 < σ) (ha : Tendsto a atTop atTop)
    (hx : ∀ᶠ k in atTop, ‖p - x k‖ ≤ C / a k ^ (1 / (ξ * σ))) :
    Tendsto x atTop (𝓝 p) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_powerPenalty_rate (C := C) hξ hσ).comp ha)
  exact hx.mono fun k hk => by rw [norm_sub_rev]; exact hk

/-- One threshold suffices for every sequence of exact solves. Capping it
by the reciprocal penalty also forces the smoothing parameter to vanish.
The update test for this cap is `IsPenaltyUpdate.eventually_le_threshold_iff`. -/
theorem exists_powerPenalty_convergence [∀ i, FiniteDimensional ℝ (E i)] {F : X → X} {p : X}
    (hφ : IsNegSmoothing φ) (ha : ∀ μ, 0 < μ → Antitone (φ μ)) (hF : Continuous F)
    (hp : UniformBlockP F ρ ξ) (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ)
    (hs : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i)) :
    ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℕ → ℝ} {x : ℕ → X}, Tendsto α atTop atTop →
        (∀ᶠ k in atTop, 0 < μ k ∧ μ k ≤ min (δ (α k)) (1 / α k) ∧
          IsPowerPenaltySolution φ F (μ k) (α k) σ (x k)) →
        Tendsto μ atTop (𝓝[>] 0) ∧ Tendsto x atTop (𝓝 p) := by
  obtain ⟨C, _, δ, hδ, rate⟩ := exists_powerPenalty_rate hφ ha hF hp hρ hξ hσ hs
  refine ⟨δ, hδ, ?_⟩
  intro μ α x hα hx
  constructor
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, hx.mono fun _ hk => hk.1⟩
    exact squeeze_zero' (hx.mono fun _ hk => hk.1.le)
      (hx.mono fun _ hk => hk.2.1.trans (min_le_right _ _)) (hα.const_div_atTop 1)
  · apply tendsto_of_powerPenalty_rate (C := C) hξ hσ hα
    filter_upwards [hx, hα.eventually_gt_atTop 0] with k hk hak
    exact rate hk.1 hak (hk.2.1.trans (min_le_left _ _)) hk.2.2

end Optimlib
