import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples

section PowerLimit

local notation "Line" => PiLp 2 (fun _ : Unit => WithLp 2 (ℝ × ℝ))
local notation "Pair" => PiLp 2 (fun _ : Fin 2 => WithLp 2 (ℝ × ℝ))

private def AxisConverges (a m : ℕ → ℝ) (σ : ℝ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → ∀ z : ℕ → Line,
    (∀ k, IsPowerPenaltySolution sqrtNegSmoothing (fun y => y + socAxisPoint ℝ c)
      (m k) (a k) σ (z k)) → Tendsto z atTop (𝓝 0)

theorem powerPenalty_three_exponents {a m : ℕ → ℝ} (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) :
    ((Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k) atTop (𝓝 0)) ↔
      AxisConverges a m (1 / 2)) ∧
    ((Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k ^ 2) atTop (𝓝 0)) ↔
      AxisConverges a m 1) ∧
    ((Tendsto a atTop atTop ∧ Tendsto (fun k => a k * m k ^ 4) atTop (𝓝 0)) ↔
      AxisConverges a m 2) := by
  have hhalf := sqrtPowerPenalty_scale_iff ℝ (show (0 : ℝ) < 1 / 2 by norm_num) ha hm
  have hone := sqrtPowerPenalty_scale_iff ℝ one_pos ha hm
  have htwo := sqrtPowerPenalty_scale_iff ℝ two_pos ha hm
  norm_num [Real.rpow_two] at hhalf hone htwo
  exact ⟨hhalf, hone, htwo⟩

theorem powerPenalty_separates_scales {σ : ℝ} (hσ : 0 < σ) :
    ∃ a m : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, 0 < m k) ∧
      Tendsto a atTop atTop ∧ Tendsto m atTop (𝓝 0) ∧
      (∀ k, a k * m k ^ σ = 1) ∧ AxisConverges a m σ ∧ ¬ AxisConverges a m (σ / 2) := by
  let a (k : ℕ) := (2 : ℝ) ^ k
  let m (k : ℕ) := (a k)⁻¹ ^ σ⁻¹
  have ha (k : ℕ) : 0 < a k := by unfold a; positivity
  have hm (k : ℕ) : 0 < m k := Real.rpow_pos_of_pos (inv_pos.mpr (ha k)) _
  have hat : Tendsto a atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hi : Tendsto (fun k => (a k)⁻¹) atTop (𝓝 0) := hat.inv_tendsto_atTop
  have hmσ (k : ℕ) : m k ^ σ = (a k)⁻¹ :=
    Real.rpow_inv_rpow (inv_pos.mpr (ha k)).le hσ.ne'
  have hscale (k : ℕ) : a k * m k ^ σ = 1 := by rw [hmσ, mul_inv_cancel₀ (ha k).ne']
  refine ⟨a, m, ha, hm, hat, hi.rpow_const_nhds_zero (inv_pos.mpr hσ), hscale,
    (sqrtPowerPenalty_scale_iff ℝ hσ ha hm).mp ⟨hat, ?_⟩, ?_⟩
  · refine hi.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [two_mul, Real.rpow_add (hm k), ← mul_assoc, hscale, one_mul, hmσ]
  intro h
  have hlim := ((sqrtPowerPenalty_scale_iff ℝ (half_pos hσ) ha hm).mpr h).2
  simp only [mul_div_cancel₀ σ two_ne_zero, hscale] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

theorem powerPenalty_inexact_without_conservative {σ : ℝ} (hσ : 0 < σ) :
    ∃ (a m : ℕ → ℝ) (x : ℕ → Line), (∀ k, a k * m k ^ σ = 1) ∧
      Tendsto m atTop (𝓝 0) ∧
      (∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing id (m k) (a k) σ (m k) (x k)) ∧
      (∀ k, ¬ IsPowerPenaltySolution sqrtNegSmoothing id (m k) (a k) σ (x k)) ∧
      Tendsto x atTop (𝓝 0) := by
  obtain ⟨a, m, ha, hm, hat, hmt, hscale, haxis, _⟩ := powerPenalty_separates_scales hσ
  choose t ht using fun k => exists_scalar_sqrtPowerPenalty (hm k).le (ha k) (hm k) hσ
  let x (k : ℕ) := socAxisPoint ℝ (t k)
  have herr (k : ℕ) (i : Unit) :
      ‖x k i - a k • socPowerPenalty sqrtNegSmoothing (m k) σ (x k i)‖ = m k := by
    rw [socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl]
    apply (sq_eq_sq₀ (norm_nonneg _) (hm k).le).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [x, socAxisPoint, Real.norm_eq_abs, ← ht k]
  have hx (k : ℕ) :
      IsInexactPowerPenaltySolution sqrtNegSmoothing id (m k) (a k) σ (m k) (x k) :=
    ⟨(hm k).le, fun i => (herr k i).le⟩
  refine ⟨a, m, x, hscale, hmt, hx, ?_, ?_⟩
  · intro k hk
    have h := herr k ()
    rw [← hk (), id_eq, sub_self, norm_zero] at h
    exact (hm k).ne h
  have hf : UniformFixedBlockP (id : Line → Line) 1 2 := uniformFixedBlockP_id
  have hc := ((sqrtPowerPenalty_scale_iff ℝ hσ ha hm).mpr haxis).2
  exact tendsto_of_sqrtPowerPenalty one_pos one_lt_two hσ continuousAt_id hf.uniformBlockP
    (by simp [socComplementaritySet]) hat hm hc hmt hx

theorem powerPenalty_two_scalar_roots {a m : ℕ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (ha : ∀ k, 0 < a k) (hm : ∀ k, 0 < m k) :
    ∃ u v : ℕ → ℝ, (∀ k, u k = a k * sqrtNegSmoothing (m k) (u k) ^ σ) ∧
      (∀ k, v k + 1 = a k * sqrtNegSmoothing (m k) (v k) ^ σ) ∧
      (Tendsto u atTop (𝓝 0) → Tendsto v atTop (𝓝 0) → AxisConverges a m σ) := by
  choose u hu using fun k => exists_scalar_sqrtPowerPenalty le_rfl (ha k) (hm k) hσ
  choose v hv using fun k => exists_scalar_sqrtPowerPenalty zero_le_one (ha k) (hm k) hσ
  simp only [add_zero] at hu
  exact ⟨u, v, hu, hv, fun hu₀ hv₀ => (sqrtPowerPenalty_scale_iff ℝ hσ ha hm).mp
    (sqrtPowerPenalty_scale_of_scalar_limits hσ ha hm hu₀ hv₀ hu hv)⟩

theorem powerPenalty_update_exponents {α μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r) :
    r * α * (μ / r ^ 4) ^ (1 / 2 : ℝ) = α * μ ^ (1 / 2 : ℝ) / r ∧
    r * α * (μ / r) ^ 2 = α * μ ^ 2 / r := by
  have hhalf := sqrtPowerPenalty_scale_step (α := α) hμ hr (show (0 : ℝ) < 1 / 2 by norm_num)
  have htwo := sqrtPowerPenalty_scale_step (α := α) hμ hr two_pos
  norm_num [Real.rpow_two] at hhalf htwo
  exact ⟨hhalf, htwo⟩

theorem powerPenalty_scheduled_pair {a m e r : ℕ → ℝ} {σ : ℝ} {x : ℕ → Pair}
    (hσ : 0 < σ) (ha : 0 < a 0) (hm : 0 < m 0) (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ k, r k = 2 ∨ r k = 4)
    (ha' : ∀ k, a (k + 1) = r k * a k)
    (hm' : ∀ k, m (k + 1) = m k / r k ^ (2 / σ))
    (hx : ∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing id (m k) (a k) σ (e k) (x k)) :
    Tendsto x atTop (𝓝 0) := by
  have hr' (k : ℕ) : 2 ≤ r k := by rcases hr k with h | h <;> norm_num [h]
  obtain ⟨hm₀, hat, hc⟩ := sqrtPowerPenalty_schedule ha hm hσ one_lt_two hr' ha' hm'
  have hf : UniformBlockP (id : Pair → Pair) (Fintype.card (Fin 2) : ℝ)⁻¹ 2 := uniformBlockP_id
  exact tendsto_of_sqrtPowerPenalty_conservative (by positivity) one_lt_two hσ continuousAt_id
    hf (by simp [socComplementaritySet]) hat hm₀ hc he hx

end PowerLimit

end Optimlib.Examples

#print axioms Optimlib.tendsto_of_sqrtPowerPenalty
#print axioms Optimlib.tendsto_of_sqrtPowerPenalty_conservative
#print axioms Optimlib.sqrtPowerPenalty_scale_step
#print axioms Optimlib.sqrtPowerPenalty_schedule
#print axioms Optimlib.exists_scalar_sqrtPowerPenalty
#print axioms Optimlib.sqrtPowerPenalty_scale_of_scalar_limits
#print axioms Optimlib.sqrtPowerPenalty_scale_iff
#print axioms Optimlib.Examples.powerPenalty_three_exponents
#print axioms Optimlib.Examples.powerPenalty_separates_scales
#print axioms Optimlib.Examples.powerPenalty_inexact_without_conservative
#print axioms Optimlib.Examples.powerPenalty_two_scalar_roots
#print axioms Optimlib.Examples.powerPenalty_update_exponents
#print axioms Optimlib.Examples.powerPenalty_scheduled_pair
