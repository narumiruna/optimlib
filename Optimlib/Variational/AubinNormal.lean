/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.MetricRegularity
public import Optimlib.Variational.NormalLimit

/-!
# Graph normal estimates for the Aubin property

A local Lipschitz bound controls every limiting normal, even without closedness.
Conversely, compactness gives a uniform strict bound on nearby normals from any
strict upper bound on the coderivative norm at the base point.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {F : X → Set Y} {x u : X} {y v : Y} {L K : ℝ}

/-- The outer norm of the limiting coderivative, including horizontal normals. -/
noncomputable def limitingCoderivativeNorm (F : X → Set Y) (x : X) (y : Y) : ℝ≥0∞ :=
  ⨆ v : Y, ⨆ _ : ‖v‖ ≤ 1, ⨆ u ∈ limitingCoderivative F x y v, ENNReal.ofReal ‖u‖

omit [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] in
/-- Bound the product distance by the sum of the two component distances. -/
theorem prodL2_dist_le (p q : WithLp 2 (X × Y)) :
    dist p q ≤ dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_of_L2, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h : 0 ≤ dist p.fst q.fst * dist p.snd q.snd := by positivity
  nlinarith

/-- Test a regular normal by moving in the direction of its input component. -/
private theorem norm_le_of_regularNormal {p w : WithLp 2 (X × Y)}
    (hw : w ∈ regularNormalConeAt (setValuedGraph F) p) (hL : 0 ≤ L)
    (ha : ∀ᶠ a in 𝓝 p.fst, ∃ b ∈ F a, dist p.snd b ≤ L * dist p.fst a) :
    ‖w.fst‖ ≤ L * ‖w.snd‖ := by
  by_cases hz : w.fst = 0
  · rw [hz, norm_zero]
    exact mul_nonneg hL (norm_nonneg _)
  let d := ‖w.fst‖⁻¹ • w.fst
  have hd : ‖d‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hz
  have hi : ⟪w.fst, d⟫ = ‖w.fst‖ := by
    unfold d
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, sq,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hpos : 0 < 1 + L := by positivity
  obtain ⟨δ, hδ, hreg⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hw.2 _ (div_pos hε hpos)))
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ha
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min hr (div_pos hδ hpos))
  let a := p.fst + t • d
  have ht₁ : dist a p.fst = t := by
    simp only [a, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le, hd,
      mul_one]
  obtain ⟨b, hba, hbd⟩ := hb (ht₁.trans_lt (lt_min_iff.mp ht').1)
  rw [dist_comm p.fst, ht₁, dist_comm] at hbd
  let q := WithLp.toLp 2 (a, b)
  have hq : dist q p ≤ t * (1 + L) := by
    refine (prodL2_dist_le q p).trans ?_
    change dist a p.fst + dist b p.snd ≤ _
    linarith
  have hiq := hreg (hq.trans_lt ((lt_div_iff₀ hpos).mp (lt_min_iff.mp ht').2)) hba
  rw [WithLp.prod_inner_apply, ← dist_eq_norm] at hiq
  change ⟪w.fst, p.fst + t • d - p.fst⟫ + ⟪w.snd, b - p.snd⟫ ≤ _ at hiq
  rw [add_sub_cancel_left, real_inner_smul_right, hi] at hiq
  have hlow := neg_le_of_abs_le (abs_real_inner_le_norm w.snd (b - p.snd))
  rw [← dist_eq_norm] at hlow
  have hu := hiq.trans (mul_le_mul_of_nonneg_left hq (div_pos hε hpos).le)
  rw [mul_comm t (1 + L), ← mul_assoc, div_mul_cancel₀ _ hpos.ne'] at hu
  apply le_of_mul_le_mul_left _ ht
  linarith [mul_le_mul_of_nonneg_left hbd (norm_nonneg w.snd)]

/-- The necessary normal estimate allows `L = 0` and `v = 0` and does not require a
locally closed graph. -/
theorem AubinWithAt.norm_le_of_mem_limitingCoderivative (h : AubinWithAt F x y L)
    (hu : u ∈ limitingCoderivative F x y v) : ‖u‖ ≤ L * ‖v‖ := by
  obtain ⟨_, hL, r, hr, ha⟩ := h
  obtain ⟨_, p, w, hp, hw, hreg⟩ := mem_limitingCoderivative_iff.mp hu
  have ht := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hw
  have hs := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hp
  rw [← norm_neg v]
  refine le_of_tendsto_of_tendsto ht.fst_nhds.norm (ht.snd_nhds.norm.const_mul L) ?_
  filter_upwards [hs.fst_nhds.eventually (ball_mem_nhds x hr),
    hs.snd_nhds.eventually (ball_mem_nhds y hr)] with n hx hy
  apply norm_le_of_regularNormal (hreg n) hL
  filter_upwards [isOpen_ball.mem_nhds hx] with a ha'
  exact ha _ a _ hx ha' hy (hreg n).1

/-- An Aubin map has no nonzero horizontal limiting normal. -/
theorem AubinAt.limitingCoderivative_zero (h : AubinAt F x y) :
    limitingCoderivative F x y 0 = {0} := by
  obtain ⟨L, h⟩ := h
  ext u
  rw [Set.mem_singleton_iff]
  constructor
  · intro hu
    have hn := h.norm_le_of_mem_limitingCoderivative hu
    simpa using hn
  · rintro rfl
    rw [mem_limitingCoderivative_iff, neg_zero]
    exact regularNormalConeAt_subset_limitingNormalConeAt _ _
      (zero_mem_regularNormalConeAt_iff.mpr h.1)

/-- Necessity gives one side of the modulus formula even without local closedness. -/
theorem limitingCoderivativeNorm_le_aubinModulus :
    limitingCoderivativeNorm F x y ≤ aubinModulus F x y := by
  refine le_iInf₂ fun L h => iSup₂_le fun v hv => iSup₂_le fun u hu => ?_
  exact ENNReal.ofReal_le_ofReal ((h.norm_le_of_mem_limitingCoderivative hu).trans
    (mul_le_of_le_one_right h.2.1 hv))

variable [FiniteDimensional ℝ X]

/-- Unbounded input covectors over the unit ball would yield a unit horizontal normal. -/
theorem limitingCoderivativeNorm_lt_top_of_zero (hz : limitingCoderivative F x y 0 = {0}) :
    limitingCoderivativeNorm F x y < ∞ := by
  by_contra! hinf
  have hex (n : ℕ) : ∃ v : Y, ‖v‖ ≤ 1 ∧ ∃ u ∈ limitingCoderivative F x y v,
      (n : ℝ) + 1 < ‖u‖ := by
    have hl := (ENNReal.ofReal_lt_top (r := (n : ℝ) + 1)).trans_le hinf
    simp only [limitingCoderivativeNorm, lt_iSup_iff, exists_prop] at hl
    obtain ⟨v, hv, u, hu, hlt⟩ := hl
    exact ⟨v, hv, u, hu, (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hlt⟩
  choose v hv u hu hlt using hex
  have hu₀ (n) : 0 < ‖u n‖ := lt_trans (by positivity) (hlt n)
  let d (n : ℕ) := ‖u n‖⁻¹ • u n
  have hd (n : ℕ) : d n ∈ sphere (0 : X) 1 := by
    rw [mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp (hu₀ n))
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : X) 1).tendsto_subseq hd
  have ht : Tendsto (fun n => ‖u n‖⁻¹ • -v n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) fun n => ?_)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr (hu₀ n).le), ← one_div]
    exact (mul_le_of_le_one_right (by positivity) (hv n)).trans
      (one_div_le_one_div_of_le (by positivity) (hlt n).le)
  have ham : a ∈ limitingCoderivative F x y 0 := by
    rw [mem_limitingCoderivative_iff, neg_zero]
    have hw := ((WithLp.prod_continuous_toLp 2 X Y).tendsto _).comp
      (hlim.prodMk_nhds (ht.comp hφ.tendsto_atTop))
    refine mem_limitingNormalConeAt_of_tendsto (mem_limitingCoderivative_iff.mp (hu 0)).1
      tendsto_const_nhds hw (.of_forall fun n => ?_)
    exact smul_mem_limitingNormalConeAt (inv_nonneg.mpr (hu₀ (φ n)).le)
      (mem_limitingCoderivative_iff.mp (hu (φ n)))
  rw [hz, Set.mem_singleton_iff] at ham
  simp [ham] at ha

variable [FiniteDimensional ℝ Y]

/-- Every strict upper bound at the reference point bounds the ratios of all nearby
nonzero limiting normals strictly. Normalize a violating normal to input norm `K`. -/
theorem eventually_norm_lt_of_limitingCoderivativeNorm_lt (hy : y ∈ F x)
    (hK : limitingCoderivativeNorm F x y < ENNReal.ofReal K) :
    ∀ᶠ p in 𝓝 (WithLp.toLp 2 (x, y)), ∀ w ∈ limitingNormalConeAt (setValuedGraph F) p,
      w ≠ 0 → ‖w.fst‖ < K * ‖w.snd‖ := by
  have hk := ENNReal.ofReal_pos.mp (zero_le.trans_lt hK)
  by_contra h
  obtain ⟨p, hp, hw⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hw
  have hex (n : ℕ) : ∃ w ∈ limitingNormalConeAt (setValuedGraph F) (p n),
      ‖w.fst‖ = K ∧ ‖w.snd‖ ≤ 1 := by
    obtain ⟨w, hm, hn, hle⟩ := hw n
    have hf : 0 < ‖w.fst‖ := by
      by_contra! hle'
      have hzero := le_antisymm hle' (norm_nonneg _)
      have hzero' := le_antisymm (nonpos_of_mul_nonpos_right (hle.trans hle') hk) (norm_nonneg _)
      apply hn
      rw [← norm_eq_zero, WithLp.prod_norm_eq_of_L2, hzero, hzero']
      simp
    have hd := div_pos hk hf
    refine ⟨_, smul_mem_limitingNormalConeAt hd.le hm, ?_, ?_⟩
    · rw [WithLp.smul_fst, norm_smul, Real.norm_of_nonneg hd.le, div_mul_cancel₀ _ hf.ne']
    · rw [WithLp.smul_snd, norm_smul, Real.norm_of_nonneg hd.le, div_mul_eq_mul_div,
        div_le_one hf]
      exact hle
  choose w hm hf hs using hex
  have hb (n : ℕ) : w n ∈ closedBall 0 (K + 1) := by
    rw [mem_closedBall]
    apply (prodL2_dist_le _ _).trans
    simpa [hf] using add_le_add (hf n).le (hs n)
  obtain ⟨z, _, φ, hφ, hz⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have hn := mem_limitingNormalConeAt_of_tendsto (mem_setValuedGraph.mpr hy)
    (hp.comp hφ.tendsto_atTop) hz (.of_forall fun n => hm (φ n))
  have hlim := ((WithLp.prod_continuous_ofLp 2 X Y).tendsto _).comp hz
  have hz₁ : K ≤ ‖z.fst‖ := ge_of_tendsto hlim.fst_nhds.norm (.of_forall fun n => (hf (φ n)).ge)
  have hz₂ : ‖-z.snd‖ ≤ 1 := by
    rw [norm_neg]
    exact le_of_tendsto hlim.snd_nhds.norm (.of_forall fun n => hs (φ n))
  have hu : z.fst ∈ limitingCoderivative F x y (-z.snd) := by
    rw [mem_limitingCoderivative_iff, neg_neg]
    exact hn
  exact hK.not_ge (le_iSup₂_of_le _ hz₂ (le_iSup₂_of_le _ hu (ENNReal.ofReal_le_ofReal hz₁)))

end Optimlib
