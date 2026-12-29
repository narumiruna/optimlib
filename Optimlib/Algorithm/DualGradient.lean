module

public import Optimlib.Algorithm.AcceleratedGradient
public import Optimlib.Algorithm.DualRecovery
public import Optimlib.Variational.NaturalResidual

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
  {f : H → EReal} {g : K → EReal} {A : H →L[ℝ] K} {μ t ε : ℝ} {M : ℝ≥0}
  {p : H} {z : K} {y : ℕ → K} {k : ℕ}

noncomputable def dualGradientStep (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K)
    (t : ℝ) (y : K) : K :=
  prox (fenchelConjugate g) t (y + t • A (dualRecovery f A y))

theorem dualGradientStep_of_zero (hg : fenchelConjugate g = fun _ => 0)
    (ht : 0 < t) (f : H → EReal) (A : H →L[ℝ] K) (y : K) :
    dualGradientStep f g A t y = y + t • A (dualRecovery f A y) := by
  rw [dualGradientStep, hg, prox_zero ht]

theorem dualGradientStep_of_indicator {S : Set K} (hg : fenchelConjugate g = convexIndicator S)
    (hne : S.Nonempty) (hcl : IsClosed S) (hc : Convex ℝ S) (ht : 0 < t)
    (f : H → EReal) (A : H →L[ℝ] K) (y : K) :
    dualGradientStep f g A t y = metricProjection hne hcl hc (y + t • A (dualRecovery f A y)) := by
  rw [dualGradientStep, hg, prox_convexIndicator_eq_iff hne hcl hc ht]
  exact (existsUnique_nearestPoint hne hcl hc _).choose_spec.1

theorem dualGradientStep_mem (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (f : H → EReal) (A : H →L[ℝ] K) (y : K) :
    dualGradientStep f g A t y ∈ effectiveDomain (fenchelConjugate g) :=
  (prox_mem_convexSubdiff (hg.fenchelConjugate hgc hgl) (convex_realEpigraph_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate g) ht _).1

theorem IsStronglyConvex.dualGradientStep_eq_prox (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hl : LowerSemicontinuous f) (hμ : 0 < μ)
    (g : K → EReal) (A : H →L[ℝ] K) (t : ℝ) (y : K) :
    dualGradientStep f g A t y = prox (fenchelConjugate g) t
      (y - t • gradient (conjugateObjective f (-A.adjoint)) y) := by
  rw [dualGradientStep, (hs.hasGradientAt_dualSmooth hf hl hμ A y).gradient, smul_neg,
    sub_neg_eq_add]

noncomputable def acceleratedDualGradient (f : H → EReal) (g : K → EReal) (A : H →L[ℝ] K)
    (t : ℝ) (y₀ : K) : ℕ → K :=
  acceleratedProximalGradient (conjugateObjective f (-A.adjoint)) (fenchelConjugate g) t y₀

@[simp] theorem acceleratedDualGradient_zero (f : H → EReal) (g : K → EReal)
    (A : H →L[ℝ] K) (t : ℝ) (y₀ : K) : acceleratedDualGradient f g A t y₀ 0 = y₀ := rfl

theorem IsStronglyConvex.acceleratedDualGradient_succ (hs : IsStronglyConvex f μ)
    (hf : IsProperFunction f) (hl : LowerSemicontinuous f) (hμ : 0 < μ)
    (g : K → EReal) (A : H →L[ℝ] K) (t : ℝ) (y₀ : K) (i : ℕ) :
    let y := acceleratedDualGradient f g A t y₀
    y (i + 1) = dualGradientStep f g A t (acceleratedExtrapolate y i) := by
  intro y
  rw [hs.dualGradientStep_eq_prox hf hl hμ]
  exact acceleratedProximalGradient_succ _ _ _ _ _

noncomputable def dualGradientGapConstant (A : H →L[ℝ] K) (μ : ℝ) (M : ℝ≥0) (B : ℝ) : ℝ :=
  B + 2 * M * ‖A‖ * √(2 * B / μ)

private theorem dualGradient_stepSize {a : ℝ} (hμ : 0 < μ) (hLt : t * (a ^ 2 / μ) ≤ 1) :
    ((a ^ 2 / μ).toNNReal : ℝ) * t ≤ 1 := by
  rw [Real.coe_toNNReal _ (div_nonneg (sq_nonneg _) hμ.le), mul_comm]
  exact hLt

namespace IsDualGradientData

variable (h : IsDualGradientData f g μ)

include h

theorem dualGradient_mem {w : ℕ → K} (ht : 0 < t)
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (w i)) (hk : 0 < k) :
    y k ∈ effectiveDomain (fenchelConjugate g) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [hstep]
  exact dualGradientStep_mem h.proper_g h.convex_g h.closed_g ht f A _

theorem dualGradient_gap_le (ht : 0 < t) (hLt : t * (‖A‖ ^ 2 / μ) ≤ 1)
    (hz : z ∈ minimizers (dualObjective f g A) (effectiveDomain (fenchelConjugate g)))
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (y i)) (hk : 0 < k) :
    dualObjective f g A (y k) - dualObjective f g A z ≤ ‖y 0 - z‖ ^ 2 / (2 * t * k) :=
  proximalGradient_gap_le
    (convexOn_conjugateObjective h.proper
      (h.strong.domain_fenchelConjugate h.proper h.closed h.pos) (-A.adjoint))
    (fun v => (h.strong.hasGradientAt_dualSmooth h.proper h.closed h.pos A v).differentiableAt)
    (h.strong.lipschitzWith_gradient_dualSmooth h.proper h.closed h.pos A)
    (h.proper_g.fenchelConjugate h.convex_g h.closed_g) (convex_realEpigraph_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate g) ht (dualGradient_stepSize h.pos hLt) hz
    (x := y) (fun i => (hstep i).trans
      (h.strong.dualGradientStep_eq_prox h.proper h.closed h.pos _ _ _ _)) hk

theorem acceleratedDualGradient_gap_le (ht : 0 < t) (hLt : t * (‖A‖ ^ 2 / μ) ≤ 1)
    (hz : z ∈ minimizers (dualObjective f g A) (effectiveDomain (fenchelConjugate g)))
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (acceleratedExtrapolate y i)) (hk : 0 < k) :
    dualObjective f g A (y k) - dualObjective f g A z ≤
      2 * ‖y 0 - z‖ ^ 2 / (t * ((k : ℝ) + 1) ^ 2) :=
  acceleratedProximalGradient_gap_le
    (convexOn_conjugateObjective h.proper
      (h.strong.domain_fenchelConjugate h.proper h.closed h.pos) (-A.adjoint))
    (fun v => (h.strong.hasGradientAt_dualSmooth h.proper h.closed h.pos A v).differentiableAt)
    (h.strong.lipschitzWith_gradient_dualSmooth h.proper h.closed h.pos A)
    (h.proper_g.fenchelConjugate h.convex_g h.closed_g) (convex_realEpigraph_fenchelConjugate g)
    (lowerSemicontinuous_fenchelConjugate g) ht (dualGradient_stepSize h.pos hLt) hz
    (x := y) (fun i => (hstep i).trans
      (h.strong.dualGradientStep_eq_prox h.proper h.closed h.pos _ _ _ _)) hk

theorem dualGradient_recovery_le (ht : 0 < t) (hLt : t * (‖A‖ ^ 2 / μ) ≤ 1)
    (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (y i)) (hk : 0 < k) :
    ‖dualRecovery f A (y k) - p‖ ≤ ‖y 0 - z‖ / √(t * μ * k) := by
  refine (h.dualRecovery_le hs (h.dualGradient_mem ht hstep hk)).trans ?_
  have hd := h.dualGradient_gap_le ht hLt (h.dual_minimizer hs) hstep hk
  have hμ := h.pos
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) hμ.le)).trans_eq ?_
  rw [show 2 * (‖y 0 - z‖ ^ 2 / (2 * t * k)) / μ =
    ‖y 0 - z‖ ^ 2 / (t * μ * k) by field_simp,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem acceleratedDualGradient_recovery_le (ht : 0 < t) (hLt : t * (‖A‖ ^ 2 / μ) ≤ 1)
    (hs : fenchelGap f g A.toLinearMap p z = 0)
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (acceleratedExtrapolate y i)) (hk : 0 < k) :
    ‖dualRecovery f A (y k) - p‖ ≤ 2 * ‖y 0 - z‖ / (√(t * μ) * ((k : ℝ) + 1)) := by
  refine (h.dualRecovery_le hs (h.dualGradient_mem ht hstep hk)).trans ?_
  have hd := h.acceleratedDualGradient_gap_le ht hLt (h.dual_minimizer hs) hstep hk
  have hμ := h.pos
  refine (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)) hμ.le)).trans_eq ?_
  rw [show 2 * (2 * ‖y 0 - z‖ ^ 2 / (t * ((k : ℝ) + 1) ^ 2)) / μ =
      (2 * ‖y 0 - z‖) ^ 2 / (t * μ * ((k : ℝ) + 1) ^ 2) by field_simp,
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity),
    Real.sqrt_mul (mul_pos ht hμ).le, Real.sqrt_sq (by positivity)]

variable (ht : 0 < t) (hLt : t * (‖A‖ ^ 2 / μ) ≤ 1)
  (hs : fenchelGap f g A.toLinearMap p z = 0)
  (hdom : effectiveDomain g = univ) (hlip : LipschitzWith M (fun z => (g z).toReal))

include hs hdom hlip

private theorem scaled_fenchelGap_le {s B : ℝ} (hs' : 1 ≤ s) (hB : 0 ≤ B)
    {v : K} (hv : v ∈ effectiveDomain (fenchelConjugate g))
    (hδ : dualObjective f g A v - dualObjective f g A z ≤ B / s ^ 2) :
    fenchelGap f g A.toLinearMap (dualRecovery f A v) v ≤
      ↑(dualGradientGapConstant A μ M B / s : ℝ) := by
  have hμ := h.pos
  have hs0 : 0 < s := zero_lt_one.trans_le hs'
  have hr := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hδ (by norm_num : (0 : ℝ) ≤ 2)) hμ.le)
  rw [show 2 * (B / s ^ 2) / μ = 2 * B / μ / s ^ 2 by ring,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hs0.le] at hr
  refine (h.fenchelGap_dualRecovery_le hs hdom hlip hv).trans (EReal.coe_le_coe ?_)
  rw [dualGradientGapConstant, add_div, mul_div_assoc (2 * M * ‖A‖)]
  exact add_le_add (hδ.trans (div_le_div_of_nonneg_left hB hs0 (le_self_pow₀ hs' (by decide))))
    (mul_le_mul_of_nonneg_left hr (by positivity))

include ht hLt

theorem dualGradient_fenchelGap_le
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (y i)) (hk : 0 < k) :
    fenchelGap f g A.toLinearMap (dualRecovery f A (y k)) (y k) ≤
      ↑(dualGradientGapConstant A μ M (‖y 0 - z‖ ^ 2 / (2 * t)) / √k : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine h.scaled_fenchelGap_le hs hdom hlip (Real.one_le_sqrt.mpr hk') (by positivity)
    (h.dualGradient_mem ht hstep hk) ?_
  rw [Real.sq_sqrt (Nat.cast_nonneg _), div_div]
  exact h.dualGradient_gap_le ht hLt (h.dual_minimizer hs) hstep hk

theorem acceleratedDualGradient_fenchelGap_le
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (acceleratedExtrapolate y i)) (hk : 0 < k) :
    fenchelGap f g A.toLinearMap (dualRecovery f A (y k)) (y k) ≤
      ↑(dualGradientGapConstant A μ M (2 * ‖y 0 - z‖ ^ 2 / t) / ((k : ℝ) + 1) : ℝ) := by
  refine h.scaled_fenchelGap_le hs hdom hlip (le_add_of_nonneg_left (Nat.cast_nonneg _))
    (by positivity) (h.dualGradient_mem ht hstep hk) ?_
  rw [div_div]
  exact h.acceleratedDualGradient_gap_le ht hLt (h.dual_minimizer hs) hstep hk

theorem dualGradient_fenchelGap_le_epsilon
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (y i)) (hk : 0 < k) (hε : 0 < ε)
    (hcount : (dualGradientGapConstant A μ M (‖y 0 - z‖ ^ 2 / (2 * t)) / ε) ^ 2 ≤ (k : ℝ)) :
    fenchelGap f g A.toLinearMap (dualRecovery f A (y k)) (y k) ≤ (ε : EReal) := by
  refine (h.dualGradient_fenchelGap_le ht hLt hs hdom hlip hstep hk).trans (EReal.coe_le_coe ?_)
  rw [div_le_iff₀' (by positivity)]
  exact (div_le_iff₀ hε).mp (Real.le_sqrt_of_sq_le hcount)

theorem acceleratedDualGradient_fenchelGap_le_epsilon
    (hstep : ∀ i, y (i + 1) = dualGradientStep f g A t (acceleratedExtrapolate y i)) (hk : 0 < k)
    (hε : 0 < ε)
    (hcount : dualGradientGapConstant A μ M (2 * ‖y 0 - z‖ ^ 2 / t) / ε ≤ (k : ℝ) + 1) :
    fenchelGap f g A.toLinearMap (dualRecovery f A (y k)) (y k) ≤ (ε : EReal) := by
  refine (h.acceleratedDualGradient_fenchelGap_le ht hLt hs hdom hlip hstep hk).trans
    (EReal.coe_le_coe ?_)
  rw [div_le_iff₀' (by positivity)]
  exact (div_le_iff₀ hε).mp hcount

end IsDualGradientData

end Optimlib
