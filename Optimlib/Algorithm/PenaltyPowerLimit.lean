module

public import Optimlib.Algorithm.PenaltyAccuracy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {μ α σ δ ξ ρ : ℝ}

private theorem shifted_scalar_le (hμ : 0 < μ) (hα : 0 < α) (hσ : 0 < σ) (hδ : 0 < δ)
    (hsmall : α * μ ^ (2 * σ) ≤ δ * δ ^ σ) {c : ℝ} (hc : δ ≤ c)
    (hlarge : c ≤ α * δ ^ σ) (t : ℝ) :
    (t - δ) * (α * sqrtNegSmoothing μ t ^ σ) ≤ (t + δ) * c := by
  have hs := isNegSmoothing_sqrtNegSmoothing.positive μ hμ t
  have hgap : t - δ ≤ t + δ := (sub_le_self _ hδ.le).trans (le_add_of_nonneg_right hδ.le)
  have hc₀ := hδ.le.trans hc
  rcases le_total δ t with ht | ht
  · have hu : sqrtNegSmoothing μ t * δ ≤ μ ^ 2 := by
      rw [← sqrtNegSmoothing_mul_add_sq μ t, mul_comm]
      exact (mul_le_mul_of_nonneg_right ht hs.le).trans (le_add_of_nonneg_right (sq_nonneg _))
    have h : α * sqrtNegSmoothing μ t ^ σ ≤ δ := by
      apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hδ σ)).mp
      rw [mul_assoc, ← Real.mul_rpow hs.le hδ.le]
      rw [Real.rpow_mul hμ.le, Real.rpow_two] at hsmall
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu hσ.le) hα.le).trans
        hsmall
    exact (mul_le_mul_of_nonneg_left (h.trans hc) (sub_nonneg.mpr ht)).trans
      (mul_le_mul_of_nonneg_right hgap hc₀)
  rcases le_total (-δ) t with ht' | ht'
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity)).trans
      (mul_nonneg (neg_le_iff_add_nonneg.mp ht') hc₀)
  have hl : δ ≤ sqrtNegSmoothing μ t :=
    (le_neg.mp ht').trans ((le_max_left _ _).trans (sqrtNegSmoothing_bounds μ hμ t).1)
  have h := hlarge.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le hl hσ.le) hα.le)
  exact (mul_le_mul_of_nonpos_left h (sub_nonpos.mpr ht)).trans
    (mul_le_mul_of_nonneg_right hgap hc₀)

section Block

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

local notation "V" => WithLp 2 (ℝ × H)

private theorem shifted_block_le (hμ : 0 < μ) (hα : 0 < α) (hσ : 0 < σ) (hδ : 0 < δ)
    (hsmall : α * μ ^ (2 * σ) ≤ δ * δ ^ σ) {p b : V}
    (hp : (p, b) ∈ socComplementaritySet H) (hlarge : δ + 2 * b.fst ≤ α * δ ^ σ)
    (x : V) :
    ⟪x - (p + δ • socUnit H),
      α • socPowerPenalty sqrtNegSmoothing μ σ x - (b + δ • socUnit H)⟫ ≤
      δ * (p.fst + 2 * b.fst + 2 * δ) := by
  have hb : 0 ≤ b.fst := (norm_nonneg b.snd).trans ((mem_secondOrderCone b).mp hp.2.1)
  have hδb : δ ≤ δ + 2 * b.fst := le_add_of_nonneg_right (by positivity)
  have h₁ := shifted_scalar_le hμ hα hσ hδ hsmall hδb hlarge (socLambdaMin x)
  have h₂ := shifted_scalar_le hμ hα hσ hδ hsmall le_rfl (hδb.trans hlarge) (socLambdaMax x)
  have hu (z : V) : ⟪socUnit H, z⟫ = z.fst := by
    simp [socUnit, WithLp.prod_inner_apply]
  have hu' (z : V) : ⟪z, socUnit H⟫ = z.fst := (real_inner_comm _ _).trans (hu z)
  have hxb : socLambdaMin x * b.fst ≤ ⟪x, b⟫ := by
    have hx : x - socLambdaMin x • socUnit H ∈ secondOrderCone H := by
      simp [socUnit, socLambdaMin]
    have h := (mem_secondOrderCone_iff_inner_nonneg H _).mp hx b hp.2.1
    rwa [inner_sub_left, real_inner_smul_left, hu, sub_nonneg] at h
  have hpz := (mem_secondOrderCone_iff_inner_nonneg H _).mp hp.1 _
    (socPowerPenalty_mem isNegSmoothing_sqrtNegSmoothing hμ σ x)
  have hz : ⟪p, b⟫ = 0 := hp.2.2
  have hf : (socPowerPenalty sqrtNegSmoothing μ σ x).fst =
      (sqrtNegSmoothing μ (socLambdaMin x) ^ σ + sqrtNegSmoothing μ (socLambdaMax x) ^ σ) / 2 := by
    rw [socPowerPenalty, socSpectralMap, socFrame_linear_combination]
    rfl
  simp only [inner_sub_left, inner_add_left, inner_sub_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, hu, hu', hz, hf, inner_socPowerPenalty]
  simp only [socUnit, WithLp.smul_fst, smul_eq_mul, WithLp.toLp_fst, socLambdaMin, socLambdaMax]
    at h₁ h₂ hxb ⊢
  linarith only [h₁, h₂, hxb, mul_nonneg hα.le hpz]

end Block

section Product

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))
local notation "U" => (WithLp.toLp 2 (fun i : ι => socUnit (E i)) : X)

private theorem shifted_error_le {F : X → X} {p x : X} {η : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) (hσ : 0 < σ) (hδ : 0 < δ)
    (hsmall : α * μ ^ (2 * σ) ≤ δ * δ ^ σ) (hlarge : δ + 2 * ‖F p‖ ≤ α * δ ^ σ)
    (hf : UniformBlockP F ρ ξ) (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i))
    (hx : ∀ i, ‖F x i - α • socPowerPenalty sqrtNegSmoothing μ σ (x i)‖ ≤ η) :
    let y := p + δ • U
    ρ * ‖x - y‖ ^ ξ ≤ δ * (‖p‖ + 2 * ‖F p‖ + 2 * δ) +
      ‖x - y‖ * (η + ‖F p + δ • U - F y‖) := by
  intro y
  obtain ⟨i, hi⟩ := hf x y
  let s := α • socPowerPenalty sqrtNegSmoothing μ σ (x i)
  let b := F p + δ • U
  have hfst (z : X) : (z i).fst ≤ ‖z‖ :=
    (le_abs_self _).trans ((WithLp.norm_fst_le ℝ _).trans (PiLp.norm_apply_le z i))
  have hshift : ⟪x i - y i, s - b i⟫ ≤ δ * (‖p‖ + 2 * ‖F p‖ + 2 * δ) := by
    have h := shifted_block_le hμ hα hσ hδ hsmall (hp i)
      (by linarith only [hlarge, hfst (F p)]) (x i)
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hfst (F p), hfst p]) hδ.le)
  have herr : ‖F x i - s + (b i - F y i)‖ ≤ η + ‖b - F y‖ :=
    (norm_add_le _ _).trans (add_le_add (hx i) (PiLp.norm_apply_le (b - F y) i))
  refine hi.trans ?_
  rw [show F x i - F y i = s - b i + (F x i - s + (b i - F y i)) by abel, inner_add_right]
  exact add_le_add hshift ((real_inner_le_norm _ _).trans (mul_le_mul
    (PiLp.norm_apply_le (x - y) i) herr (norm_nonneg _) (norm_nonneg _)))

theorem tendsto_of_sqrtPowerPenalty {F : X → X} {p : X} {x : ℕ → X} {a m e : ℕ → ℝ}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ) (hF : ContinuousAt F p)
    (hf : UniformBlockP F ρ ξ) (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i))
    (ha : Tendsto a atTop atTop) (hm : ∀ k, 0 < m k)
    (hc : Tendsto (fun k => a k * m k ^ (2 * σ)) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing F (m k) (a k) σ (e k) (x k)) :
    Tendsto x atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let c := ρ * r ^ (ξ - 1) / 3
  have hc₀ : 0 < c := by unfold c; positivity
  have hd : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hy : Tendsto (fun d : ℝ => p + d • U) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hd.smul_const U).const_add p
  have hl : Tendsto (fun d : ℝ => ‖F p + d • U - F (p + d • U)‖) (𝓝[>] 0) (𝓝 0) := by
    simpa [Function.comp_def] using
      (((hd.smul_const U).const_add (F p)).sub (hF.tendsto.comp hy)).norm
  have hb : Tendsto (fun d : ℝ => d * (‖p‖ + 2 * ‖F p‖ + 2 * d)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hd.mul ((hd.const_mul 2).const_add (‖p‖ + 2 * ‖F p‖))
  have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  obtain ⟨d, hd₀, hyr, hlc, hbc⟩ := (hpos.and ((Metric.tendsto_nhds.mp hy r hr).and
    ((hl.eventually_lt_const hc₀).and (hb.eventually_lt_const (mul_pos hc₀ hr))))).exists
  let y := p + d • U
  have hdσ := Real.rpow_pos_of_pos hd₀ σ
  filter_upwards [ha.eventually_gt_atTop 0, he.eventually_lt_const hc₀,
    hc.eventually_le_const (mul_pos hd₀ hdσ),
    (ha.atTop_mul_const hdσ).eventually_ge_atTop (d + 2 * ‖F p‖)] with k hak hek hsk hbk
  have hxy : dist (x k) y < r := by
    rw [dist_eq_norm_sub]
    by_contra! h
    have ht := hr.trans_le h
    have hu := shifted_error_le (x := x k) (hm k) hak hσ hd₀ hsk hbk hf hp (hx k).2
    have hlower : 3 * c * ‖x k - y‖ ≤ ρ * ‖x k - y‖ ^ ξ := by
      have hpow := Real.rpow_le_rpow hr.le h (sub_nonneg.mpr hξ.le)
      have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow ht.le) hρ.le
      rw [← Real.rpow_add_one ht.ne', sub_add_cancel] at hh
      unfold c
      linarith only [hh]
    linarith only [hu, hlower, hbc, mul_le_mul_of_nonneg_left h hc₀.le,
      mul_lt_mul_of_pos_left (add_lt_add hek hlc) ht]
  exact (dist_triangle (x k) y p).trans_lt ((add_lt_add hxy hyr).trans_eq (add_halves ε))

theorem tendsto_of_sqrtPowerPenalty_conservative {F : X → X} {p : X} {x : ℕ → X} {a m e : ℕ → ℝ}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hσ : 0 < σ) (hF : ContinuousAt F p)
    (hf : UniformBlockP F ρ ξ) (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i))
    (ha : Tendsto a atTop atTop) (hm : ∀ k, 0 < m k)
    (hc : Tendsto (fun k => a k * m k ^ σ) atTop (𝓝 0))
    (he : Tendsto e atTop (𝓝 0))
    (hx : ∀ k, IsInexactPowerPenaltySolution sqrtNegSmoothing F (m k) (a k) σ (e k) (x k)) :
    Tendsto x atTop (𝓝 p) := by
  apply tendsto_of_sqrtPowerPenalty hρ hξ hσ hF hf hp ha hm _ he hx
  refine ((hc.pow 2).div_atTop ha).congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0] with k hak
  rw [two_mul, Real.rpow_add (hm k)]
  field_simp

end Product

theorem sqrtPowerPenalty_scale_step {r : ℝ} (hμ : 0 < μ) (hr : 0 < r) (hσ : 0 < σ) :
    r * α * (μ / r ^ (2 / σ)) ^ σ = α * μ ^ σ / r := by
  rw [Real.div_rpow hμ.le (by positivity), ← Real.rpow_mul hr.le,
    div_mul_cancel₀ _ hσ.ne', Real.rpow_two]
  field_simp

theorem sqrtPowerPenalty_schedule {a m r : ℕ → ℝ} {q : ℝ}
    (ha : 0 < a 0) (hm : 0 < m 0) (hσ : 0 < σ)
    (hq : 1 < q) (hr : ∀ k, q ≤ r k)
    (ha' : ∀ k, a (k + 1) = r k * a k)
    (hm' : ∀ k, m (k + 1) = m k / r k ^ (2 / σ)) :
    (∀ k, 0 < m k) ∧ Tendsto a atTop atTop ∧
    Tendsto (fun k => a k * m k ^ σ) atTop (𝓝 0) := by
  have hq₀ := zero_lt_one.trans hq
  have hr₀ (k : ℕ) := hq₀.trans_le (hr k)
  have hm₀ (k : ℕ) : 0 < m k := by
    induction k with
    | zero => exact hm
    | succ k ih => rw [hm' k]; exact div_pos ih (Real.rpow_pos_of_pos (hr₀ k) _)
  have hbound (k : ℕ) : q ^ k * a 0 ≤ a k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, ha' k]
      exact mul_le_mul (hr k) ih (by positivity) (hr₀ k).le
  have hat := tendsto_atTop_mono hbound ((tendsto_pow_atTop_atTop_of_one_lt hq).atTop_mul_const ha)
  refine ⟨hm₀, hat, (hat.const_div_atTop (a 0 * (a 0 * m 0 ^ σ))).congr' ?_⟩
  refine Eventually.of_forall fun k => ?_
  dsimp only
  rw [div_eq_iff (lt_of_lt_of_le (by positivity) (hbound k)).ne', mul_comm _ (a k)]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ha' k, hm' k, sqrtPowerPenalty_scale_step (hm₀ k) (hr₀ k) hσ, mul_assoc,
      mul_left_comm (r k), mul_div_cancel₀ _ (hr₀ k).ne']
    exact ih

end Optimlib
