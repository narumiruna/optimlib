module

public import Mathlib.Data.List.TFAE
public import Optimlib.Algorithm.GradientDescent
public import Optimlib.Convex.ErrorBound
import Mathlib.Tactic.TFAE

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {f : H → ℝ} {x : ℕ → H} {L : ℝ≥0} {m μ : ℝ} {p : H}

private theorem sqrt_lt_one {q : ℝ} (hq : q < 1) : Real.sqrt q < 1 :=
  (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)

section Descent

variable (hd : Differentiable ℝ f) (hL : LipschitzWith L (gradient f))
  (hstep : ∀ i, x (i + 1) = x i - (L : ℝ)⁻¹ • gradient f (x i))
  (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ))

include hd hL hstep hμ hμL

theorem gradientDescent_gap_le_geometric_of_pl (hpl : HasPL f m μ) (k : ℕ) :
    f (x k) - m ≤ (1 - μ / (L : ℝ)) ^ k * (f (x 0) - m) := by
  have hpos := hμ.trans_le hμL
  refine le_geom (u := fun i => f (x i) - m)
    (sub_nonneg.mpr ((div_le_one hpos).mpr hμL)) k fun i _ => ?_
  have h := (hpl (x i)).trans (gradientDescent_norm_gradient_sq_le hd hL hpos hstep i)
  field_simp
  linarith only [h]

theorem gradientDescent_exists_tendsto_of_pl (hp : IsMinOn f univ p) (hpl : HasPL f (f p) μ) :
    ∃ y ∈ minimizers f univ, Tendsto x atTop (𝓝 y) ∧
      ∀ k : ℕ, dist (x k) y ≤ Real.sqrt (2 * (f (x 0) - f p) / L) *
        Real.sqrt (1 - μ / (L : ℝ)) ^ k / (1 - Real.sqrt (1 - μ / (L : ℝ))) := by
  have hpos := hμ.trans_le hμL
  let q := 1 - μ / (L : ℝ)
  let C := Real.sqrt (2 * (f (x 0) - f p) / L)
  have hq : 0 ≤ q := sub_nonneg.mpr ((div_le_one hpos).mpr hμL)
  have hq' : q < 1 := sub_lt_self _ (div_pos hμ hpos)
  have hr : Real.sqrt q < 1 := sqrt_lt_one hq'
  have hb (i : ℕ) : 0 ≤ f (x i) - f p := sub_nonneg.mpr (hp (mem_univ _))
  have hg := gradientDescent_gap_le_geometric_of_pl hd hL hstep hμ hμL hpl
  have hs (i : ℕ) : dist (x i) (x (i + 1)) ≤ C * Real.sqrt q ^ i := by
    rw [hstep, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg (by positivity)]
    apply le_of_sq_le_sq _ (by unfold C; positivity)
    unfold C
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul, Real.sq_sqrt hq,
      Real.sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (hb 0)) hpos.le)]
    have h := gradientDescent_norm_gradient_sq_le hd hL hpos hstep i
    have hi : f (x i) - f p ≤ q ^ i * (f (x 0) - f p) := hg i
    field_simp
    linarith only [h, mul_le_mul_of_nonneg_left hi hpos.le,
      mul_nonneg hpos.le (hb (i + 1))]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hr hs)
  have he : f y - f p = 0 := tendsto_nhds_unique
    (((hd.continuous.tendsto y).comp hy).sub_const (f p))
    (tendsto_zero_of_le_geometric hq hq' hb hg)
  refine ⟨y, ⟨mem_univ _, ?_⟩, hy, dist_le_of_le_geometric_of_tendsto _ _ hr hs hy⟩
  exact fun _ hz => (sub_eq_zero.mp he).le.trans (hp hz)

end Descent

theorem HasPL.solutionQuadraticGrowth (hpl : HasPL f (f p) μ)
    (hd : Differentiable ℝ f) (hL : LipschitzWith L (gradient f))
    (hμ : 0 < μ) (hμL : μ ≤ (L : ℝ)) (hp : IsMinOn f univ p) :
    HasSolutionQuadraticGrowth f (f p) (L * (1 - Real.sqrt (1 - μ / (L : ℝ))) ^ 2) := by
  refine ⟨⟨p, mem_univ p, hp⟩, fun z => ?_⟩
  have hpos := hμ.trans_le hμL
  have hr := sub_pos.mpr (sqrt_lt_one (sub_lt_self (1 : ℝ) (div_pos hμ hpos)))
  obtain ⟨y, hy, _, h⟩ := gradientDescent_exists_tendsto_of_pl hd hL
    (gradientDescent_succ f (L : ℝ)⁻¹ z) hμ hμL hp hpl
  have h0 := h 0
  rw [gradientDescent_zero, pow_zero, mul_one] at h0
  have he := (le_div_iff₀ hr).mp ((infDist_le_dist_of_mem hy).trans h0)
  have hb := sub_nonneg.mpr (isMinOn_iff.mp hp z (mem_univ _))
  have hs := pow_le_pow_left₀ (mul_nonneg infDist_nonneg hr.le) he 2
  rw [Real.sq_sqrt (by positivity), le_div_iff₀ hpos] at hs
  linarith only [hs]

theorem solution_error_bounds_tfae (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
    (hL : LipschitzWith L (gradient f)) (hpos : 0 < L) (hp : IsMinOn f univ p) :
    List.TFAE [∃ α > 0, HasSolutionQuadraticGrowth f (f p) α,
      ∃ β > 0, HasRestrictedSecant f β,
      ∃ κ > 0, HasGradientErrorBound f κ,
      ∃ μ > 0, HasPL f (f p) μ] := by
  tfae_have 1 → 2 := by
    rintro ⟨α, hα, hg⟩
    exact ⟨α / 2, by positivity, hg.restrictedSecant hc hd hp⟩
  tfae_have 2 → 3 := by
    rintro ⟨β, hβ, hr⟩
    exact ⟨β⁻¹, by positivity, hr.gradientErrorBound hc hd hβ⟩
  tfae_have 3 → 4 := by
    rintro ⟨κ, hκ, hb⟩
    exact ⟨1 / (2 * κ), by positivity, hb.pl hc hd hp hκ⟩
  tfae_have 4 → 1 := by
    rintro ⟨μ, hμ, hpl⟩
    have hL' := NNReal.coe_pos.mpr hpos
    have hμ' := lt_min hμ hL'
    have hpl' : HasPL f (f p) (min μ (L : ℝ)) := fun z =>
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
        (sub_nonneg.mpr (hp (mem_univ z)))).trans (hpl z)
    have hr := sub_pos.mpr (sqrt_lt_one (sub_lt_self (1 : ℝ) (div_pos hμ' hL')))
    exact ⟨_, mul_pos hL' (sq_pos_of_pos hr),
      hpl'.solutionQuadraticGrowth hd hL hμ' (min_le_right _ _) hp⟩
  tfae_finish

end Optimlib
