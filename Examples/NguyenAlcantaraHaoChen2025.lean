/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Nguyen, Alcantara, Hao and Chen (2025), §§2–3

[Smoothing penalty approach for solving second-order cone complementarity problems](https://math.ntnu.edu.tw/~jschen/Papers/SPPA-SOCCP-JOGO-2025.pdf#page=3).
The paper's single block has total dimension `n + 1` here. The smaller spectral value
comes first, and the negative part is the projection of the negated input.
-/

namespace Optimlib.NguyenAlcantaraHaoChen2025

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "V" => WithLp 2 (ℝ × E)

/-- Equation (4). On the scalar axis any unit vector gives the same sum. -/
theorem spectral_decomposition (x : V) (w : E)
    (hd : x.snd ≠ 0 → w = NormedSpace.normalize x.snd) :
    x = socLambdaMin x • socFrameMin w + socLambdaMax x • socFrameMax w := by
  by_cases hu : x.snd = 0
  · simp only [socLambdaMin, socLambdaMax, hu, norm_zero, sub_zero, add_zero, socFrame_eq_weights]
    exact (socSpectralMap_id x).symm.trans (socSpectralMap_of_snd_eq_zero id x hu)
  · rw [hd hu]
    exact soc_spectral_decomposition x

/-- Both parts of equation (5), expressed in the same frame of `x`. -/
theorem projection_parts (x : V) (w : E) (hw : ‖w‖ = 1)
    (hd : x.snd ≠ 0 → w = NormedSpace.normalize x.snd) :
    coneProjection (secondOrderCone E) x =
        max (socLambdaMin x) 0 • socFrameMin w + max (socLambdaMax x) 0 • socFrameMax w ∧
    coneProjection (secondOrderCone E) (-x) =
        max (-socLambdaMin x) 0 • socFrameMin w + max (-socLambdaMax x) 0 • socFrameMax w := by
  have h (f : ℝ → ℝ) : socSpectralMap f x =
      f (socLambdaMin x) • socFrameMin w + f (socLambdaMax x) • socFrameMax w := by
    exact (congrArg (socSpectralMap f) (spectral_decomposition x w hd)).trans
      (socSpectralMap_frame f hw _ _)
  rw [coneProjection_secondOrderCone_eq_socPosPart, coneProjection_secondOrderCone_neg_eq_socNegPart]
  exact ⟨h (fun a => max a 0), h (fun a => max (-a) 0)⟩

/-- A one-dimensional block has no unit vector in its vector component. -/
theorem ray_projection_parts (x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 0))) :
    let K := secondOrderCone (EuclideanSpace ℝ (Fin 0))
    coneProjection K x = WithLp.toLp 2 (max x.fst 0, 0) ∧
    coneProjection K (-x) = WithLp.toLp 2 (max (-x.fst) 0, 0) := by
  have h : x.snd = 0 := Subsingleton.elim _ _
  dsimp only
  rw [coneProjection_secondOrderCone_neg_eq_socNegPart, coneProjection_secondOrderCone_eq_socPosPart]
  exact ⟨socSpectralMap_of_snd_eq_zero (fun a => max a 0) x h,
    socSpectralMap_of_snd_eq_zero (fun a => max (-a) 0) x h⟩

end Optimlib.NguyenAlcantaraHaoChen2025

/-!
### A single ray with the identity map

Take one block of total dimension one and `σ = 1`. The paper does not require
Assumption 2.1 for this power (p. 42). We use the square-root smoothing with
antitone values, not an antitone derivative.
-/

set_option autoImplicit false

namespace Optimlib.NguyenAlcantaraHaoChen2025.LinearExample

open Filter Topology

local notation "E₀" => EuclideanSpace ℝ (Fin 0)
local notation "X" => PiLp 2 (fun _ : Fin 1 => WithLp 2 (ℝ × E₀))

/-- The only block is a witness for every pair in Definition 3.1. -/
theorem fixedBlock : UniformFixedBlockP (id : X → X) 1 2 :=
  uniformFixedBlockP_id

/-- The origin solves the original complementarity problem. -/
theorem zero_solution (i : Fin 1) :
    ((0 : X) i, id (0 : X) i) ∈ socComplementaritySet E₀ := by
  simp [socComplementaritySet]

/-- The Fischer–Burmeister merit also detects this solution. -/
theorem zero_merit (i : Fin 1) : socFBMerit ((0 : X) i) (id (0 : X) i) = 0 :=
  (socFBMerit_eq_zero_iff _ _).mpr (zero_solution i)

/-- The projection residual (21) vanishes at the solution. -/
theorem zero_residual : socPenaltyResidual id (0 : X) = 0 :=
  (socPenaltyResidual_eq_zero_iff _ _).mpr zero_solution

/-- Embed a scalar in the single block. -/
noncomputable def ray (t : ℝ) : X :=
  WithLp.toLp 2 fun _ => WithLp.toLp 2 (t, 0)

/-- A closed-form candidate for equation (10). -/
noncomputable def exactPoint (μ α : ℝ) : X :=
  ray (α * μ / Real.sqrt (1 + α))

variable {μ α : ℝ}

private theorem scalar_equation (hμ : 0 < μ) (hα : 0 < α) :
    α * μ / Real.sqrt (1 + α) =
      α * sqrtNegSmoothing μ (α * μ / Real.sqrt (1 + α)) := by
  have he : Real.sqrt ((α * μ / Real.sqrt (1 + α)) ^ 2 + 4 * μ ^ 2) =
      (α + 2) * μ / Real.sqrt (1 + α) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), div_pow, div_pow,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [sqrtNegSmoothing, he]
  ring

/-- The scalar equation yields an exact solution in every block, for all positive
parameters. The vector component has dimension zero. -/
theorem exactPoint_solves (hμ : 0 < μ) (hα : 0 < α) :
    IsPowerPenaltySolution sqrtNegSmoothing id μ α 1 (exactPoint μ α) := by
  intro i
  rw [socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl, Real.rpow_one, ← WithLp.toLp_smul]
  apply congrArg (WithLp.toLp 2)
  exact Prod.ext (scalar_equation hμ hα) (smul_zero α).symm

/-- Here the image is the point itself, so the exact solution is primal feasible. -/
theorem exactPoint_mem (hμ : 0 < μ) (hα : 0 < α) (i : Fin 1) :
    exactPoint μ α i ∈ secondOrderCone E₀ :=
  (exactPoint_solves hμ hα).mem isNegSmoothing_sqrtNegSmoothing hμ hα i

/-- For the identity map the projection in (21) is always zero. -/
theorem ray_residual (t : ℝ) : socPenaltyResidual id (ray t) = |t| := by
  have h : coneProjection (secondOrderCone E₀) 0 = 0 := by
    simp [coneProjection_eq_iff_inner_le_zero]
  simp [socPenaltyResidual, ray, h, Finset.sup'_const]

/-- Algorithm 1 does not stop at equality with the tolerance. The feasible initial
point gives the smoothing reduction in (19), but (20) still uses `μ = 1/2`. -/
theorem first_step :
    IsPenaltyStep sqrtNegSmoothing id 1 (1 / 2) 2 (1 / 2) (1 / 2) 1
      (ray 1) (1 / 2) 1 (exactPoint (1 / 2) 1) (1 / 4) 1 := by
  refine ⟨by simp [ray_residual], ?_, exactPoint_solves one_half_pos one_pos⟩
  have h : socPenaltyViolation (ray 1) = 0 := by
    simp [socPenaltyViolation_eq_zero_iff, ray]
  norm_num [penaltyUpdate, h]

/-- Equation (16) gives one constant for all penalties. Only the threshold for
the smoothing parameter may depend on the penalty. -/
theorem exactPoint_rate :
    ∃ C : ℝ, 0 < C ∧ ∃ δ : ℝ → ℝ, (∀ a, 0 < a → 0 < δ a) ∧
      ∀ {μ α : ℝ}, 0 < μ → 0 < α → μ ≤ δ α →
        ‖(0 : X) - exactPoint μ α‖ ≤ C / α ^ ((1 : ℝ) / 2) := by
  obtain ⟨C, hC, δ, hδ, rate⟩ := exists_powerPenalty_rate
    isNegSmoothing_sqrtNegSmoothing antitone_sqrtNegSmoothing continuous_id
    fixedBlock.uniformBlockP one_pos one_lt_two one_pos zero_solution
  refine ⟨C, hC, δ, hδ, fun hμ hα h => ?_⟩
  simpa only [mul_one] using rate hμ hα h (exactPoint_solves hμ hα)

/-- A penalty schedule for exact equations, independent of Algorithm 1. -/
noncomputable def penalty (k : ℕ) : ℝ := k + 1

theorem penalty_pos (k : ℕ) : 0 < penalty k := by
  unfold penalty
  positivity

theorem penalty_tendsto : Tendsto penalty atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- Bound smoothing by both the threshold in (16) and the reciprocal penalty.
These are exact solves of (10), not a run of the parameter update (19). -/
theorem convergent_solves :
    ∃ μ : ℕ → ℝ, (∀ k, 0 < μ k) ∧ Tendsto μ atTop (𝓝[>] 0) ∧
      (∀ k, IsPowerPenaltySolution sqrtNegSmoothing id (μ k) (penalty k) 1
        (exactPoint (μ k) (penalty k))) ∧
      Tendsto (fun k => exactPoint (μ k) (penalty k)) atTop (𝓝 0) := by
  obtain ⟨C, _, δ, hδ, rate⟩ := exactPoint_rate
  let μ (k : ℕ) := min (1 / penalty k) (δ (penalty k))
  have hμ (k : ℕ) : 0 < μ k :=
    lt_min (one_div_pos.mpr (penalty_pos k)) (hδ _ (penalty_pos k))
  refine ⟨μ, hμ, ?_, fun k => exactPoint_solves (hμ k) (penalty_pos k), ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall hμ⟩
    exact tendsto_const_nhds.squeeze tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k => (hμ k).le) (fun _ => min_le_left _ _)
  · apply tendsto_of_powerPenalty_rate (C := C) one_lt_two one_pos penalty_tendsto
    refine Eventually.of_forall fun k => ?_
    rw [mul_one]
    exact rate (hμ k) (penalty_pos k) (min_le_right _ _)

/-- A slower decay of smoothing exactly cancels the penalty factor in `exactPoint`. -/
noncomputable def slowSmoothing (k : ℕ) : ℝ :=
  Real.sqrt (1 + penalty k) / penalty k

theorem slowSmoothing_pos (k : ℕ) : 0 < slowSmoothing k := by
  have := penalty_pos k
  unfold slowSmoothing
  positivity

theorem slowSmoothing_tendsto : Tendsto slowSmoothing atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall slowSmoothing_pos⟩
  have hi : Tendsto (fun k => 1 / penalty k) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h := ((hi.pow 2).add hi).sqrt
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_zero] at h
  refine h.congr fun k => ?_
  have ha := penalty_pos k
  have he : (1 / penalty k) ^ 2 + 1 / penalty k = (1 + penalty k) / penalty k ^ 2 := by
    field_simp
  rw [he, Real.sqrt_div (by positivity), Real.sqrt_sq ha.le, slowSmoothing]

/-- The separate limits `μ → 0⁺` and `α → +∞` do not suffice. With this choice
the constant sequence at one solves every equation but has residual one. -/
theorem uncoupled_solves :
    (∀ k, IsPowerPenaltySolution sqrtNegSmoothing id (slowSmoothing k) (penalty k) 1 (ray 1)) ∧
      socPenaltyResidual id (ray 1) = 1 ∧
      ¬ Tendsto (fun _ : ℕ => ray 1) atTop (𝓝 0) := by
  have hr : socPenaltyResidual id (ray 1) = 1 := by simp [ray_residual]
  refine ⟨fun k => ?_, hr, ?_⟩
  · have ha := penalty_pos k
    have he : exactPoint (slowSmoothing k) (penalty k) = ray 1 := by
      unfold exactPoint slowSmoothing
      rw [mul_div_cancel₀ _ ha.ne', div_self (by positivity)]
    exact he ▸ exactPoint_solves (slowSmoothing_pos k) ha
  · intro h
    have he : ray 1 = 0 := tendsto_nhds_unique tendsto_const_nhds h
    rw [he, zero_residual] at hr
    exact zero_ne_one hr

/-- A positive smoothing with the required pointwise limit but increasing
values far out on the positive ray. -/
noncomputable def escapingSmoothing (μ t : ℝ) : ℝ :=
  (1 - μ * t) ^ 2 * sqrtNegSmoothing μ t + μ * t ^ 2

theorem escapingSmoothing_spec : IsNegSmoothing escapingSmoothing := by
  have hs := isNegSmoothing_sqrtNegSmoothing
  constructor
  · intro μ hμ t
    by_cases ht : t = 0
    · simpa [escapingSmoothing, ht] using hs.positive μ hμ 0
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sq_nonneg _) (hs.positive μ hμ t).le) (by positivity)
  · intro p hp
    exact (((contDiffAt_const.sub (contDiffAt_fst.mul contDiffAt_snd)).pow 2).mul
      (hs.smooth p hp)).add (contDiffAt_fst.mul (contDiffAt_snd.pow 2))
  · intro t
    have hm : Tendsto (fun μ : ℝ => μ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    have h := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hm.mul_const t)).pow 2).mul
      (hs.tendsto t)
    simpa [escapingSmoothing] using h.add (hm.mul_const (t ^ 2))

theorem escapingSmoothing_not_antitone : ¬ Antitone (escapingSmoothing (1 / 2)) := by
  intro ha
  have h := ha (show (0 : ℝ) ≤ 2 by norm_num)
  unfold escapingSmoothing at h
  rw [sqrtNegSmoothing_zero _ (by norm_num)] at h
  norm_num at h

/-- At power and penalty one the equation has the exact solution `1 / μ`. -/
theorem escaping_solves (hμ : 0 < μ) :
    IsPowerPenaltySolution escapingSmoothing id μ 1 1 (ray μ⁻¹) := by
  intro i
  rw [one_smul, socPowerPenalty_of_snd_eq_zero _ _ _ _ rfl, Real.rpow_one]
  have h : escapingSmoothing μ μ⁻¹ = μ⁻¹ := by
    simp [escapingSmoothing, hμ.ne', sq]
  change WithLp.toLp 2 (μ⁻¹, (0 : E₀)) = WithLp.toLp 2 (escapingSmoothing μ μ⁻¹, 0)
  rw [h]

/-- Pointwise smoothing alone does not ensure (16), even for `σ = α = 1`.
For any proposed constant and threshold there is a violating exact solution. -/
theorem escaping_unbounded (C δ : ℝ) (hC : 0 < C) (hδ : 0 < δ) :
    ∃ μ : ℝ, 0 < μ ∧ μ ≤ δ ∧ ∃ x : X,
      IsPowerPenaltySolution escapingSmoothing id μ 1 1 x ∧ C < ‖0 - x‖ := by
  let μ := min δ (C + 1)⁻¹
  have hμ : 0 < μ := lt_min hδ (by positivity)
  refine ⟨μ, hμ, min_le_left _ _, ray μ⁻¹, escaping_solves hμ, ?_⟩
  have ht : C < μ⁻¹ := calc
    C < C + 1 := lt_add_one C
    _ = ((C + 1)⁻¹)⁻¹ := (inv_inv _).symm
    _ ≤ μ⁻¹ := inv_anti₀ hμ (min_le_right _ _)
  rw [zero_sub, norm_neg]
  refine ht.trans_le ?_
  have h := (WithLp.norm_fst_le ℝ (ray μ⁻¹ 0)).trans (PiLp.norm_apply_le _ 0)
  simpa [ray, abs_of_pos hμ] using h

end Optimlib.NguyenAlcantaraHaoChen2025.LinearExample
