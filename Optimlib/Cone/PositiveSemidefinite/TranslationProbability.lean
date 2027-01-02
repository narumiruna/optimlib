module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry
public import Optimlib.Cone.PositiveSemidefinite.MarginPair
public import Optimlib.Analysis.HeightRange
import Optimlib.Cone.PositiveSemidefinite.MarginTransfer
import Optimlib.Cone.PositiveSemidefinite.TranslationConstruction
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open Finset HeightRange SymmetricMatrix SymmetricGrid PenalizedMinimizer
open scoped RealInnerProductSpace Matrix.Norms.L2Operator BigOperators Classical

variable {n m W : ℕ} {K B τ ε : ℝ}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => SymmetricMatrix (Fin n)
local notation "Grid" => SymmetricGrid n m W
local notation "P" => gridSystem n m W

/-- Tang and Lim, arXiv:2612.27844, Lemma 5, Case 1. -/
theorem high_cost_expect_le (hn : 2 ≤ n) (hm : 1 ≤ m) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ W) (hK : 0 < K) (hk : K ≤ 0.001 * m)
    (ht : 0 ≤ τ) (hp : Precision W m τ ε) (base : Fin m → Y)
    (event : Grid → Prop) [DecidablePred event] (pair : Grid → X → Y → Prop)
    (hpair : ∀ u, event u → ∃ x Z, pair u x Z ∧
      (∀ E, RationalSubspace.IsRational E → cost W E < K → τ < distance x E) ∧
      (∀ F, RationalSubspace.IsRational F → cost W F < K → τ < distance (coef Z) F))
    (hcross : ∀ u v x x' Z Z', pair u x Z → pair v x' Z' →
      ⟪x', (rowMap (perturb base u) - rowMap (perturb base v)) Z⟫ ≤ ε) :
    (𝔼 u, if event u then (1 : ℝ) else 0) ≤ (W : ℝ) ^ (-K / 2) := by
  have hw' : 1 < (W : ℝ) := (one_lt_pow₀ (show 1 < (n : ℝ) by exact_mod_cast hn)
    (by decide : 100000 ≠ 0)).trans_le hw
  refine grid_le hn hd hw hK (hk.trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)))
    rfl entry_le_norm (valid_zero n m W) event ?_
  choose! x Z hpairs hE hF using hpair
  intro T hT hne a s ha hs
  have he (u : Grid) (hu : u ∈ T) := (mem_filter.mp (hT hu)).2
  obtain ⟨E, he₁, hrat, hcost, hst⟩ := exists_stable hw' ha.1
  obtain ⟨F, he₂, hrat', hcost', hst'⟩ := exists_stable hw' ha.2.1
  have h₁ := hcost.trans ha.2.2.1
  have h₂ := hcost'.trans ha.2.2.2
  have hv : (P).valid (E, F) s := ⟨hrat, hrat', h₁, h₂⟩
  have hc : Cross T x (fun u => coef (Z u)) ε := by
    intro u hu v hv z z' hcol
    rw [shiftMap_of_collision base hcol]
    exact hcross v u _ _ _ _ (hpairs v (he v hv)) (hpairs u (he u hu))
  obtain ⟨b⟩ := (geometry hn hm hd hw).step hn hd hw hne hv (hs.trans_le hk) hst hst' ht hp hc
    fun u hu =>
    ⟨hE u (he u hu) E hrat (h₁.trans_lt hs), hF u (he u hu) F hrat' (h₂.trans_lt hs)⟩
  exact ⟨b.relax ⟨he₁, he₂⟩⟩

theorem precision_of_bound (hB : 16 ≤ B) (hm : (W : ℝ) ^ m ≤ B) :
    Precision W m (B ^ 60)⁻¹ (16 * B ^ 4 * (B ^ 160)⁻¹) := by
  intro a b q ha hb hq
  have h := TranslationError.mul_sq_le hB (hq.trans hm) (TranslationError.div_le hB ha hb le_rfl)
  simpa only [one_pow] using (TranslationError.negligible hB (le_refl 1) h).1.le

variable [NeZero n] (base : Fin m → SymmetricMatrix (Fin n))

local notation "A[" u "]" => rowMap (perturb base u)
local notation "δ" => (B ^ 160)⁻¹
local notation "H[" x "]" => HasHighCost W (B ^ 60)⁻¹ m x

private theorem tolerance (hB : 16 ≤ B) : (B ^ 160)⁻¹ ≤ 1 / (2 * B) := by
  rw [one_div, inv_le_inv₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right (by linarith only [hB] : 2 ≤ B) (by positivity)).trans
    (by rw [← sq]; exact pow_le_pow_right₀ (by linarith only [hB]) (by decide))

private theorem far {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    (h : HasHighCost W (B ^ 60)⁻¹ m v) (E : Submodule ℝ (ι → ℝ))
    (he : RationalSubspace.IsRational E) (hs : cost W E < 0.001 * m) :
    (B ^ 60)⁻¹ < distance v E :=
  lt_of_not_ge fun hd => h E he hs (approximates_iff_distance_le.mpr hd)

/-- Tang and Lim, arXiv:2612.27844, §4, with the tolerances B⁻¹⁶⁰ and B⁻⁶⁰. -/
theorem high_cost (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hd : m < n * (n + 1) / 2) (hw : (n : ℝ) ^ 100000 ≤ W)
    (hB : 16 ≤ B) (hmB : (W : ℝ) ^ m ≤ B) (ha : ∀ u : Grid, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B) :
    (∀ b : X, B⁻¹ ≤ ‖b.ofLp‖ →
      (𝔼 u : Grid, if |sdpPrimalMargin A[u] b| ≤ δ ∧
        ∃ x Z, PrimalMarginPair A[u] b x Z ∧ H[x] ∧ H[coef Z] then (1 : ℝ) else 0) ≤
          (W : ℝ) ^ (-(0.001 * (m : ℝ)) / 2)) ∧
    (∀ c : Y, c.minEigenvalue ≤ -B⁻¹ →
      (𝔼 u : Grid, if |sdpDualMargin A[u] c| ≤ δ ∧
        ∃ x Z, DualMarginPair A[u] c x Z ∧ H[x] ∧ H[coef Z] then (1 : ℝ) else 0) ≤
          (W : ℝ) ^ (-(0.001 * (m : ℝ)) / 2)) := by
  have hK : 0 < 0.001 * (m : ℝ) := by positivity
  have hd₀ : 1 ≤ B := by linarith only [hB]
  have hp := precision_of_bound hB hmB
  constructor
  · intro b hb
    refine high_cost_expect_le hn hm hd hw hK le_rfl (by positivity) hp base _
      (fun u x Z => |sdpPrimalMargin A[u] b| ≤ δ ∧ PrimalMarginPair A[u] b x Z) ?_ ?_
    · rintro u ⟨hf, x, Z, hx, he, hg⟩
      exact ⟨x, Z, ⟨hf, hx⟩, far he, far hg⟩
    · rintro u v x y Z Y' ⟨hf, hx⟩ ⟨hg, hy⟩
      exact hx.cross_le hy hd₀ (by positivity) (tolerance hB)
        (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hz) hb hf hg
  · intro c hc
    refine high_cost_expect_le hn hm hd hw hK le_rfl (by positivity) hp base _
      (fun u x Z => |sdpDualMargin A[u] c| ≤ δ ∧ DualMarginPair A[u] c x Z) ?_ ?_
    · rintro u ⟨hf, x, Z, hx, he, hg⟩
      exact ⟨x, Z, ⟨hf, hx⟩, far he, far hg⟩
    · rintro u v x y Z Y' ⟨hf, hx⟩ ⟨hg, hy⟩
      exact hx.cross_le hy hd₀ (by positivity) (tolerance hB)
        (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha v) hz) hc hf hg

end Optimlib.TranslationCount
