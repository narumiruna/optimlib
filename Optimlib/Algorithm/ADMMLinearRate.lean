module

public import Optimlib.Algorithm.ADMMSplitting
public import Optimlib.Algorithm.DualRecovery
public import Optimlib.Variational.NaturalResidual

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib.ADMMProblem

private theorem reflection_sq_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {t m M : ℝ} (ht : 0 < t) (hm : 0 < m) (hM : 0 < M) {d e : H}
    (hi : m * ‖d‖ ^ 2 ≤ ⟪e, d⟫) (he : ‖e‖ ≤ M * ‖d‖) :
    ‖d - t • e‖ ^ 2 ≤ (1 - 4 * t * m / (1 + t * M) ^ 2) * ‖d + t • e‖ ^ 2 := by
  have h : ‖d + t • e‖ ≤ (1 + t * M) * ‖d‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg ht.le, add_mul, one_mul, mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left he ht.le) _
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow] at hs
  have hb : 4 * t * m / (1 + t * M) ^ 2 * ‖d + t • e‖ ^ 2 ≤ 4 * t * m * ‖d‖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc (4 * t * m),
      mul_comm (‖d‖ ^ 2)]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  rw [sub_mul, one_mul]
  refine le_trans ?_ (sub_le_sub_left hb _)
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right, real_inner_comm]
  linarith only [mul_le_mul_of_nonneg_left hi ht.le]

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
  (P : ADMMProblem X Z Y)

structure LinearRateData (μ : ℝ) (L : ℝ≥0) (α : ℝ) : Prop where
  domain : effectiveDomain P.f = Set.univ
  strong : IsStronglyConvex P.f μ
  diff : Differentiable ℝ (fun x => (P.f x).toReal)
  lip : LipschitzWith L (gradient fun x => (P.f x).toReal)
  μ_pos : 0 < μ
  L_pos : 0 < L
  α_pos : 0 < α
  adjoint_lower : ∀ v, α * ‖v‖ ≤ ‖P.A.toContinuousLinearMap.adjoint v‖

noncomputable def dualFBound (μ : ℝ) (L : ℝ≥0) (α : ℝ) : ℝ :=
  max (α ^ 2 / L) (‖P.A.toContinuousLinearMap‖ ^ 2 / μ)

noncomputable def reflectedFactor (μ : ℝ) (L : ℝ≥0) (α : ℝ) : ℝ≥0 :=
  NNReal.mk (√(1 - 4 * P.ρ * (α ^ 2 / L) / (1 + P.ρ * P.dualFBound μ L α) ^ 2))
    (Real.sqrt_nonneg _)

noncomputable def dualRate (μ : ℝ) (L : ℝ≥0) (α : ℝ) : ℝ≥0 :=
  NNReal.mk ((1 + (P.reflectedFactor μ L α : ℝ)) / 2) (by positivity)

variable {P} {μ α : ℝ} {L : ℝ≥0} {p : ADMMState X Z Y} {u : ℕ → ADMMState X Z Y}

namespace LinearRateData

variable (h : P.LinearRateData μ L α)

include h

private theorem conjugate_ne_top (x : X) : fenchelConjugate P.f x ≠ ⊤ := by
  change x ∈ effectiveDomain (fenchelConjugate P.f)
  rw [h.strong.domain_fenchelConjugate P.proper_f P.closed_f h.μ_pos]
  exact Set.mem_univ _

theorem hasGradientAt_dualF (y : Y) :
    HasGradientAt (fun v => (P.dualF v).toReal)
      (P.b - P.A (dualRecovery P.f P.A.toContinuousLinearMap y)) y := by
  have he : (fun v => (P.dualF v).toReal) = (fun v => ⟪P.b, v⟫) +
      conjugateObjective P.f (-P.A.toContinuousLinearMap.adjoint) := by
    funext v
    rw [dualF, admmDualBlock, EReal.toReal_add (h.conjugate_ne_top _)
      (P.proper_f.fenchelConjugate_ne_bot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
      EReal.toReal_coe, add_comm]
    rfl
  rw [he, hasGradientAt_iff_hasFDerivAt, sub_eq_add_neg, map_add]
  exact (innerSL ℝ P.b).hasFDerivAt.add (h.strong.hasGradientAt_dualSmooth P.proper_f
    P.closed_f h.μ_pos P.A.toContinuousLinearMap y).hasFDerivAt

theorem lipschitzWith_gradient_dualF :
    LipschitzWith (P.dualFBound μ L α).toNNReal (gradient fun y => (P.dualF y).toReal) := by
  have hl := h.strong.lipschitzWith_gradient_dualSmooth P.proper_f P.closed_f h.μ_pos
    P.A.toContinuousLinearMap
  refine lipschitzWith_iff_norm_sub_le.mpr fun y z => ?_
  have hle := (hl.weaken (Real.toNNReal_le_toNNReal (le_max_right (α ^ 2 / L) _))).norm_sub_le y z
  have hg := h.strong.hasGradientAt_dualSmooth P.proper_f P.closed_f h.μ_pos
    P.A.toContinuousLinearMap
  rw [(hg y).gradient, (hg z).gradient, neg_sub_neg] at hle
  rw [(h.hasGradientAt_dualF y).gradient, (h.hasGradientAt_dualF z).gradient,
    sub_sub_sub_cancel_left]
  exact hle

theorem isStronglyMonotoneOn_gradient_dualF :
    IsStronglyMonotoneOn Set.univ (gradient fun y => (P.dualF y).toReal) (α ^ 2 / L) := by
  have hc := (convex_realEpigraph_iff_on_domain P.proper_f).mp P.convex_f
  rw [h.domain] at hc
  let A := P.A.toContinuousLinearMap
  have hg (y : Y) : gradient (fun x => (P.f x).toReal) (dualRecovery P.f A y) = -A.adjoint y := by
    have hs := h.strong.dualRecovery_subgradient P.proper_f P.closed_f h.μ_pos A y
    rw [(hasGradientAt_iff_convexSubdiff_eq_singleton P.proper_f P.convex_f
      (by simp [h.domain])).mp (h.diff _).hasGradientAt, Set.mem_singleton_iff] at hs
    exact hs.symm
  intro y _ z _
  have hi := gradient_cocoercive_of_convexOn hc h.diff h.L_pos h.lip
    (dualRecovery P.f A y) (dualRecovery P.f A z)
  rw [hg, hg, neg_sub_neg, ← map_sub, ← neg_sub y z, map_neg, norm_neg, inner_neg_left,
    ContinuousLinearMap.adjoint_inner_left, map_sub A, ← inner_neg_right, neg_sub,
    real_inner_comm] at hi
  have hα := pow_le_pow_left₀ (mul_nonneg h.α_pos.le (norm_nonneg _)) (h.adjoint_lower (y - z)) 2
  rw [mul_pow] at hα
  rw [(h.hasGradientAt_dualF y).gradient, (h.hasGradientAt_dualF z).gradient,
    sub_sub_sub_cancel_left, div_mul_eq_mul_div, div_le_iff₀ (show 0 < (L : ℝ) from h.L_pos),
    mul_comm _ (L : ℝ)]
  exact hα.trans hi

private theorem modulus_pos : 0 < α ^ 2 / (L : ℝ) :=
  div_pos (pow_pos h.α_pos _) h.L_pos

private theorem bound_pos : 0 < P.dualFBound μ L α :=
  h.modulus_pos.trans_le (le_max_left _ _)

theorem reflectedFactor_radicand_nonneg :
    0 ≤ 1 - 4 * P.ρ * (α ^ 2 / L) / (1 + P.ρ * P.dualFBound μ L α) ^ 2 := by
  have ht := P.ρ_pos
  have hM := h.bound_pos
  rw [sub_nonneg, div_le_iff₀ (by positivity), one_mul]
  have hm : α ^ 2 / L ≤ P.dualFBound μ L α := le_max_left _ _
  refine le_trans (mul_le_mul_of_nonneg_left hm (by positivity)) ?_
  linarith only [sq_nonneg (1 - P.ρ * P.dualFBound μ L α)]

theorem reflectedFactor_lt_one : P.reflectedFactor μ L α < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, reflectedFactor, NNReal.coe_mk, Real.sqrt_lt' one_pos,
    one_pow, sub_lt_self_iff]
  have ht := P.ρ_pos
  have hm := h.modulus_pos
  have hM := h.bound_pos
  positivity

theorem dualRate_lt_one : P.dualRate μ L α < 1 := by
  rw [← NNReal.coe_lt_coe, NNReal.coe_one, dualRate, NNReal.coe_mk]
  linarith only [NNReal.coe_lt_coe.mpr h.reflectedFactor_lt_one, NNReal.coe_one]

private theorem prox_dualF_eq (x : Y) :
    x - prox P.dualF P.ρ x = P.ρ • gradient (fun y => (P.dualF y).toReal) (prox P.dualF P.ρ x) := by
  have hdom : effectiveDomain P.dualF = Set.univ :=
    Set.eq_univ_of_forall fun _ => EReal.add_ne_top (h.conjugate_ne_top _) (EReal.coe_ne_top _)
  have hp : IsProperFunction P.dualF :=
    ⟨fun _ => EReal.add_ne_bot_iff.mpr ⟨P.proper_f.fenchelConjugate_ne_bot _, EReal.coe_ne_bot _⟩,
      by rw [hdom]; exact Set.univ_nonempty⟩
  have hs := prox_mem_convexSubdiff hp P.convex_dualF P.closed_dualF P.ρ_pos x
  have hg := h.hasGradientAt_dualF (prox P.dualF P.ρ x)
  rw [(hasGradientAt_iff_convexSubdiff_eq_singleton hp P.convex_dualF (by simp [hdom])).mp hg,
    Set.mem_singleton_iff] at hs
  rw [hg.gradient, ← hs, smul_inv_smul₀ P.ρ_pos.ne']

theorem contractingWith_reflected_dualF :
    ContractingWith (P.reflectedFactor μ L α) (reflectedResolvent (prox P.dualF P.ρ)) := by
  refine ⟨h.reflectedFactor_lt_one, lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_⟩
  let J := prox P.dualF P.ρ
  let G := gradient fun y => (P.dualF y).toReal
  let d := J x - J y
  let e := G (J x) - G (J y)
  have he : ‖e‖ ≤ P.dualFBound μ L α * ‖d‖ := by
    simpa only [Real.coe_toNNReal _ h.bound_pos.le] using
      h.lipschitzWith_gradient_dualF.norm_sub_le (J x) (J y)
  have hi := h.isStronglyMonotoneOn_gradient_dualF (J x) (Set.mem_univ _) (J y) (Set.mem_univ _)
  have hs : P.ρ • e = (x - J x) - (y - J y) := by
    unfold e
    rw [smul_sub, h.prox_dualF_eq x, h.prox_dualF_eq y]
  have ha : d + P.ρ • e = x - y := by rw [hs]; unfold d; abel
  have hb : d - P.ρ • e = reflectedResolvent J x - reflectedResolvent J y := by
    rw [hs]; unfold d reflectedResolvent; abel
  have hsq := reflection_sq_le P.ρ_pos h.modulus_pos h.bound_pos hi he
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, reflectedFactor, NNReal.coe_mk,
    Real.sq_sqrt h.reflectedFactor_radicand_nonneg]
  rw [ha, hb] at hsq
  exact hsq

theorem contractingWith_dualDR (hp : P.IsSaddle p) :
    ContractingWith (P.dualRate μ L α) P.dualDR := by
  have hg : LipschitzWith 1 (reflectedResolvent (prox P.dualG P.ρ)) :=
    isFirmlyNonexpansive_iff_reflection.mp
      (isFirmlyNonexpansive_prox hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos)
  have hl := h.contractingWith_reflected_dualF.toLipschitzWith.comp hg
  rw [mul_one] at hl
  refine ⟨h.dualRate_lt_one, lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_⟩
  rw [dualDR, douglasRachford_eq_average, douglasRachford_eq_average, add_sub_add_comm,
    ← smul_sub, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), dualRate, NNReal.coe_mk]
  have hr := hl.norm_sub_le x y
  simp only [Function.comp_apply] at hr
  linarith only [hr]

end LinearRateData

theorem IsOrbit.dual_linear_rate (hu : P.IsOrbit u) (hp : P.IsSaddle p)
    (h : P.LinearRateData μ L α) (k : ℕ) :
    ‖(u (k + 1)).y - p.y‖ ≤ ‖P.dualPoint (u (k + 1)) - P.dualPoint p‖ ∧
      ‖P.dualPoint (u (k + 1)) - P.dualPoint p‖ ≤
        (P.dualRate μ L α : ℝ) ^ k * ‖P.dualPoint (u 1) - P.dualPoint p‖ := by
  constructor
  · have hg := isFirmlyNonexpansive_prox hp.proper_dualG P.convex_dualG P.closed_dualG P.ρ_pos
    simpa only [(hu k).prox_dualG, hp.dual_fixedPoint.2, NNReal.coe_one, one_mul] using
      hg.lipschitz.norm_sub_le (P.dualPoint (u (k + 1))) (P.dualPoint p)
  have hi := ((h.contractingWith_dualDR hp).toLipschitzWith.iterate k).norm_sub_le
    (P.dualPoint (u 1)) (P.dualPoint p)
  rw [← hu.dualPoint_eq_iterate, Function.IsFixedPt.iterate hp.dual_fixedPoint.1 k,
    NNReal.coe_pow] at hi
  exact hi

end Optimlib.ADMMProblem
