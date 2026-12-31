module

public import Optimlib.Algorithm.PenaltyStep
public import Optimlib.Cone.SecondOrder.PenaltyIdentity

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i : ι, NormedAddCommGroup (E i)] [∀ i : ι, InnerProductSpace ℝ (E i)]
local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))
variable {μ α σ ξ ρ η : ℝ}

def IsInexactPowerPenaltySolution (φ : ℝ → ℝ → ℝ) (F : X → X) (μ α σ η : ℝ) (x : X) : Prop :=
  0 ≤ η ∧ ∀ i, ‖F x i - α • socPowerPenalty φ μ σ (x i)‖ ≤ η

omit [Fintype ι] in
theorem isInexactPowerPenaltySolution_zero_iff {φ : ℝ → ℝ → ℝ} {F : X → X} {x : X} :
    IsInexactPowerPenaltySolution φ F μ α σ 0 x ↔ IsPowerPenaltySolution φ F μ α σ x := by
  simp [IsInexactPowerPenaltySolution, IsPowerPenaltySolution, sub_eq_zero]

theorem IsInexactPowerPenaltySolution.sqrt_bound {F : X → X} {p x : X} (hμ : 0 < μ) (hα : 0 < α)
    (hf : UniformBlockP F ρ ξ) (hp : ∀ i : ι, (p i, F p i) ∈ socComplementaritySet (E i))
    (hx : IsInexactPowerPenaltySolution sqrtNegSmoothing F μ α 1 η x) :
    ρ * ‖p - x‖ ^ ξ ≤ α * μ ^ 2 + ‖F p‖ ^ 2 / (4 * α) + ‖p - x‖ * η := by
  obtain ⟨i, hi⟩ := hf p x
  let y := α • socPowerPenalty sqrtNegSmoothing μ 1 (x i)
  have herr : ‖y - F x i‖ ≤ η := by rw [norm_sub_rev]; exact hx.2 i
  have hu : ⟪p i - x i, y - F x i⟫ ≤ ‖p - x‖ * η :=
    (real_inner_le_norm _ _).trans (mul_le_mul (PiLp.norm_apply_le (p - x) i) herr
      (norm_nonneg _) (norm_nonneg _))
  have hv : ‖F p i‖ ^ 2 / (4 * α) ≤ ‖F p‖ ^ 2 / (4 * α) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ _) 2)
      (by positivity)
  have h := socComplementarity_sqrtPenalty_le hμ hα (hp i) (x i)
  refine hi.trans ?_
  rw [show F p i - F x i = (F p i - y) + (y - F x i) by abel, inner_add_right]
  exact add_le_add (h.trans (add_le_add_right hv _)) hu

theorem IsPowerPenaltySolution.sqrt_bound {F : X → X} {p x : X} (hμ : 0 < μ) (hα : 0 < α)
    (hf : UniformBlockP F ρ ξ)
    (hp : ∀ i : ι, (p i, F p i) ∈ socComplementaritySet (E i))
    (hx : IsPowerPenaltySolution sqrtNegSmoothing F μ α 1 x) :
    ρ * ‖p - x‖ ^ ξ ≤ α * μ ^ 2 + ‖F p‖ ^ 2 / (4 * α) := by
  simpa using (isInexactPowerPenaltySolution_zero_iff.mpr hx).sqrt_bound hμ hα hf hp

theorem tendsto_inexact_sqrtPenalty {F : X → X} {p : X} {x : ℕ → X} {a m e : ℕ → ℝ}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hf : UniformBlockP F ρ ξ)
    (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i))
    (ha : Tendsto a atTop atTop) (hm : ∀ k, 0 < m k)
    (hc : Tendsto (fun k => a k * (m k) ^ 2) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing F (m k) (a k) 1 (e k) (x k)) :
    Tendsto x atTop (𝓝 p) := by
  have hB : Tendsto (fun k => a k * (m k) ^ 2 + ‖F p‖ ^ 2 / (4 * a k)) atTop (𝓝 0) := by
    simpa using hc.add ((ha.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)).const_div_atTop (‖F p‖ ^ 2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ρ * ε ^ (ξ - 1) / 2
  have hcpos : 0 < c := by unfold c; positivity
  filter_upwards [ha.eventually_gt_atTop 0, hB.eventually_lt_const (mul_pos hcpos hε),
    he.eventually_lt_const hcpos] with k hak hbk hek
  rw [dist_eq_norm_sub']
  by_contra! hd
  have hd0 := hε.trans_le hd
  have hl : 2 * c * ‖p - x k‖ ≤ ρ * ‖p - x k‖ ^ ξ := by
    have hr := Real.rpow_le_rpow hε.le hd (sub_nonneg.mpr hξ.le)
    have hi := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hd0.le) hρ.le
    rw [← Real.rpow_add_one hd0.ne', sub_add_cancel] at hi
    unfold c
    linarith only [hi]
  have hu := (hx k).sqrt_bound (hm k) hak hf hp
  linarith only [hu, hl, hbk, mul_lt_mul_of_pos_left hek hd0, mul_le_mul_of_nonneg_left hd hcpos.le]

theorem eventually_socPenaltyResidual_lt [Nonempty ι] [∀ i, CompleteSpace (E i)] {F : X → X}
    {p : X} {x : ℕ → X} {ε : ℝ} (hε : 0 < ε) (hF : ContinuousAt F p)
    (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i))
    (hx : Tendsto x atTop (𝓝 p)) :
    ∀ᶠ k in atTop, socPenaltyResidual F (x k) < ε := by
  simp only [socPenaltyResidual_lt_iff]
  refine eventually_all.mpr fun i => ?_
  have hi := PiLp.continuous_apply 2 (fun i => WithLp 2 (ℝ × E i)) i
  have hu := hi.continuousAt.tendsto.comp hx
  have hv := hi.continuousAt.tendsto.comp (hF.tendsto.comp hx)
  have hh := (hu.sub ((lipschitzWith_coneProjection (secondOrderCone (E i))).continuous.continuousAt.tendsto.comp
    (hu.sub hv))).norm
  rw [(mem_socComplementaritySet_iff _ _).mp (hp i), sub_self, norm_zero] at hh
  exact hh.eventually_lt_const hε

end Optimlib
