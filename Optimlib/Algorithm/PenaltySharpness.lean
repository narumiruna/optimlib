module

public import Optimlib.Algorithm.PenaltyPowerLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

variable {μ α σ : ℝ}

theorem exists_scalar_sqrtPowerPenalty {c : ℝ} (hc : 0 ≤ c)
    (hα : 0 < α) (hμ : 0 < μ) (hσ : 0 < σ) :
    ∃ t : ℝ, t + c = α * sqrtNegSmoothing μ t ^ σ := by
  let g (t : ℝ) := t + c - α * sqrtNegSmoothing μ t ^ σ
  have hg : Continuous g := by
    unfold g sqrtNegSmoothing
    fun_prop (disch := positivity)
  have hl : g (-c) ≤ 0 := by
    have hs := isNegSmoothing_sqrtNegSmoothing.positive μ hμ (-c)
    exact sub_nonpos.mpr ((neg_add_cancel c).le.trans (by positivity))
  have hu : 0 ≤ g (α * μ ^ σ) := by
    have h := antitone_sqrtNegSmoothing μ hμ (show 0 ≤ α * μ ^ σ by positivity)
    rw [sqrtNegSmoothing_zero μ hμ] at h
    have hs := isNegSmoothing_sqrtNegSmoothing.positive μ hμ (α * μ ^ σ)
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le h hσ.le)
      hα.le).trans (le_add_of_nonneg_right hc))
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc
    ((neg_nonpos.mpr hc).trans (by positivity : 0 ≤ α * μ ^ σ)) hg.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (g (-c)) (g (α * μ ^ σ)) from ⟨hl, hu⟩)
  exact ⟨t, sub_eq_zero.mp ht⟩

private theorem scaled_root {t z : ℝ} (hα : 0 < α) (hμ : 0 < μ) (hσ : 0 < σ)
    (hz : z = α * sqrtNegSmoothing μ t ^ σ) :
    α ^ σ⁻¹ * μ ^ 2 = t * z ^ σ⁻¹ + (α ^ σ⁻¹)⁻¹ * (z ^ σ⁻¹) ^ 2 := by
  have hs := isNegSmoothing_sqrtNegSmoothing.positive μ hμ t
  rw [hz, Real.mul_rpow hα.le (Real.rpow_nonneg hs.le _), Real.rpow_rpow_inv hs.le hσ.ne',
    ← sqrtNegSmoothing_mul_add_sq μ t]
  have hpos := Real.rpow_pos_of_pos hα σ⁻¹
  field_simp

theorem sqrtPowerPenalty_scale_of_scalar_limits {a m u v : ℕ → ℝ}
    (hσ : 0 < σ) (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k)
    (hu : Tendsto u atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 0))
    (hu' : ∀ k, u k = a k * sqrtNegSmoothing (m k) (u k) ^ σ)
    (hv' : ∀ k, v k + 1 = a k * sqrtNegSmoothing (m k) (v k) ^ σ) :
    Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k ^ (2 * σ)) atTop (𝓝 0) := by
  let A (k : ℕ) := a k ^ σ⁻¹
  let U (k : ℕ) := u k ^ σ⁻¹
  let V (k : ℕ) := (v k + 1) ^ σ⁻¹
  have hU : Tendsto U atTop (𝓝 0) := hu.rpow_const_nhds_zero (inv_pos.mpr hσ)
  have hV : Tendsto V atTop (𝓝 1) := by
    simpa [V] using (hv.add_const 1).rpow_const (Or.inr (inv_pos.mpr hσ).le)
  have hn : Tendsto (fun k => u k * U k - v k * V k) atTop (𝓝 0) := by
    simpa using (hu.mul hU).sub (hv.mul hV)
  have hd : Tendsto (fun k => (V k) ^ 2 - (U k) ^ 2) atTop (𝓝 1) := by
    simpa using (hV.pow 2).sub (hU.pow 2)
  have hi : Tendsto (fun k => (A k)⁻¹) atTop (𝓝 0) := by
    have h := hn.div hd one_ne_zero
    rw [zero_div] at h
    refine h.congr' ?_
    filter_upwards [hd.eventually_ne one_ne_zero] with k hk
    rw [Pi.div_apply, div_eq_iff hk]
    unfold A U V
    linarith only [scaled_root (ha k) (hm k) hσ (hu' k), scaled_root (ha k) (hm k) hσ (hv' k)]
  have htop : Tendsto A atTop atTop := by
    have hi' : Tendsto (fun k => (A k)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hi, Eventually.of_forall fun k =>
        inv_pos.mpr (Real.rpow_pos_of_pos (ha k) _)⟩
    simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp hi'
  have hs : Tendsto (fun k => A k * m k ^ 2) atTop (𝓝 0) := by
    have h := (hu.mul hU).add (hi.mul (hU.pow 2))
    simp only [zero_mul, add_zero] at h
    exact h.congr' (Eventually.of_forall fun k => (scaled_root (ha k) (hm k) hσ (hu' k)).symm)
  constructor
  · exact ((tendsto_rpow_atTop hσ).comp htop).congr'
      (Eventually.of_forall fun k => Real.rpow_inv_rpow (ha k).le hσ.ne')
  refine (hs.rpow_const_nhds_zero hσ).congr' (Eventually.of_forall fun k => ?_)
  dsimp [A]
  rw [Real.mul_rpow (Real.rpow_nonneg (ha k).le _) (sq_nonneg _),
    Real.rpow_inv_rpow (ha k).le hσ.ne', Real.rpow_mul (hm k).le, Real.rpow_two]

noncomputable def socAxisPoint (H : Type*) [NormedAddCommGroup H] (t : ℝ) :
    PiLp 2 (fun _ : Unit => WithLp 2 (ℝ × H)) := WithLp.toLp 2 fun _ => WithLp.toLp 2 (t, 0)

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "V" => WithLp 2 (ℝ × H)
local notation "X" => PiLp 2 (fun _ : Unit => V)

theorem sqrtPowerPenalty_scale_iff {a m : ℕ → ℝ} (hσ : 0 < σ)
    (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) :
    (Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k ^ (2 * σ)) atTop (𝓝 0)) ↔
      ∀ c : ℝ, 0 ≤ c → ∀ z : ℕ → X,
        (∀ k, IsPowerPenaltySolution sqrtNegSmoothing (fun y => y + socAxisPoint H c)
          (m k) (a k) σ (z k)) → Tendsto z atTop (𝓝 0) := by
  constructor
  · rintro ⟨hat, hmt⟩ c hc z hz
    have hf : UniformBlockP (fun y : X => y + socAxisPoint H c) 1 2 := by
      intro x y
      simpa only [PiLp.add_apply, add_sub_add_right_eq_sub, id_eq] using
        (uniformFixedBlockP_id (H := fun _ : Unit => V)).uniformBlockP x y
    have hp (i : Unit) : ((0 : X) i, ((0 : X) + socAxisPoint H c) i) ∈
        socComplementaritySet H := by
      simp [socComplementaritySet, socAxisPoint, hc]
    exact tendsto_of_sqrtPowerPenalty (e := fun _ => 0) one_pos one_lt_two hσ
      (continuous_id.add continuous_const).continuousAt hf hp hat hm hmt tendsto_const_nhds
      (fun k => isInexactPowerPenaltySolution_zero_iff.mpr (hz k))
  intro h
  have hroot (c : ℝ) (hc : 0 ≤ c) : ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ k, t k + c = a k * sqrtNegSmoothing (m k) (t k) ^ σ := by
    choose t ht using fun k => exists_scalar_sqrtPowerPenalty hc (ha k) (hm k) hσ
    refine ⟨t, ?_, ht⟩
    have hl := h c hc (fun k => socAxisPoint H (t k)) (by
      intro k i
      rw [socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
      simp [socAxisPoint, WithLp.ext_iff, ht k])
    have hfst := (WithLp.continuous_fst 2 ℝ H).comp (PiLp.continuous_apply 2 (fun _ : Unit => V) ())
    simpa [Function.comp_def, socAxisPoint] using hfst.continuousAt.tendsto.comp hl
  obtain ⟨u, hu, hu'⟩ := hroot 0 le_rfl
  obtain ⟨v, hv, hv'⟩ := hroot 1 zero_le_one
  simp only [add_zero] at hu'
  exact sqrtPowerPenalty_scale_of_scalar_limits hσ ha hm hu hv hu' hv'

theorem sqrtPenalty_scale_iff {a m : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) :
    (Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k ^ 2) atTop (𝓝 0)) ↔
      ∀ c : ℝ, 0 ≤ c → ∀ z : ℕ → X,
        (∀ k, IsPowerPenaltySolution sqrtNegSmoothing (fun y => y + socAxisPoint H c)
          (m k) (a k) 1 (z k)) → Tendsto z atTop (𝓝 0) := by
  simpa only [mul_one, Real.rpow_two] using sqrtPowerPenalty_scale_iff H one_pos ha hm

end Optimlib
