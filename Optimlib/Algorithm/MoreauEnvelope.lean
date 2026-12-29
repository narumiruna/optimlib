/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Analysis.Averaged
public import Optimlib.Convex.ConjugateClosed
public import Optimlib.Cone.Moreau
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Moreau decomposition and envelope

Conjugation turns the proximal residual into a second proximal point at the reciprocal
step. The envelope is a finite infimum for a closed proper convex function in finite
dimensions. A two-sided quadratic bound gives its gradient without differentiating `prox`.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] {f : H → EReal} {t : ℝ}

/-- The extended infimum retains the value `⊤` for an empty effective domain. -/
noncomputable def moreauEnvelopeValue (f : H → EReal) (t : ℝ) (x : H) : EReal :=
  ⨅ y, proxObjective f t x y

private theorem moreauEnvelopeValue_eq_of_isMinOn {x p : H}
    (hp : IsMinOn (proxObjective f t x) Set.univ p) :
    moreauEnvelopeValue f t x = proxObjective f t x p :=
  le_antisymm (iInf_le _ p) (le_iInf (isMinOn_univ_iff.mp hp))

variable [InnerProductSpace ℝ H]

/-- For a cone indicator the conjugate uses the nonpositive polar, not the positive dual. -/
theorem fenchelConjugate_convexIndicator_cone [CompleteSpace H] (K : ProperCone ℝ H) :
    fenchelConjugate (convexIndicator (K : Set H)) =
      convexIndicator (conePolar (K : Set H) : Set H) := by
  funext u
  by_cases hu : u ∈ conePolar (K : Set H)
  · rw [convexIndicator_of_mem hu]
    refine le_antisymm ?_ ?_
    · rw [← EReal.coe_zero, fenchelConjugate_le_coe_iff]
      intro y
      by_cases hy : y ∈ K
      · rw [convexIndicator_of_mem hy, sub_zero, EReal.coe_nonpos]
        exact mem_conePolar.mp hu y hy
      · rw [convexIndicator_of_notMem hy]
        exact le_top
    · simpa [K.zero_mem] using inner_sub_le_fenchelConjugate (convexIndicator (K : Set H)) 0 u
  rw [convexIndicator_of_notMem hu, EReal.eq_top_iff_forall_lt]
  rw [mem_conePolar] at hu
  push Not at hu
  obtain ⟨y, hy, hyu⟩ := hu
  intro r
  have ha : 0 ≤ (|r| + 1) / ⟪u, y⟫ := by positivity
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (((|r| + 1) / ⟪u, y⟫) • y) u)
  rw [convexIndicator_of_mem (K.smul_mem hy ha), sub_zero, EReal.coe_lt_coe_iff,
    real_inner_smul_right, div_mul_cancel₀ _ hyu.ne']
  exact lt_add_of_le_of_pos (le_abs_self _) zero_lt_one

section Finite

variable [FiniteDimensional ℝ H]

/-- Moreau's decomposition at any positive step, with both the dual input and step rescaled. -/
theorem prox_add_smul_prox_fenchelConjugate (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    prox f t x + t • prox (fenchelConjugate f) t⁻¹ (t⁻¹ • x) = x := by
  have he : prox (fenchelConjugate f) t⁻¹ (t⁻¹ • x) = t⁻¹ • (x - prox f t x) := by
    rw [prox_eq_iff (hf.fenchelConjugate hc hl) (convex_realEpigraph_fenchelConjugate f)
      (lowerSemicontinuous_fenchelConjugate f) (inv_pos.mpr ht), inv_inv, ← smul_sub,
      sub_sub_cancel, smul_inv_smul₀ ht.ne', ← mem_convexSubdiff_iff_mem_convexSubdiff_conjugate hf hc hl]
    exact prox_mem_convexSubdiff hf hc hl ht x
  rw [he, smul_inv_smul₀ ht.ne', add_sub_cancel]

/-- The proximal point attains the extended infimum. -/
theorem moreauEnvelopeValue_eq_proxObjective (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    moreauEnvelopeValue f t x = proxObjective f t x (prox f t x) :=
  moreauEnvelopeValue_eq_of_isMinOn ((prox_eq_iff_isMinOn hf hc hl ht x _).mp rfl)

/-- Neither infinite value occurs: the proximal point lies in the effective domain. -/
theorem moreauEnvelopeValue_finite (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    moreauEnvelopeValue f t x ≠ ⊤ ∧ moreauEnvelopeValue f t x ≠ ⊥ := by
  rw [moreauEnvelopeValue_eq_proxObjective hf hc hl ht, proxObjective,
    ← hf.coe_toReal (prox_mem_convexSubdiff hf hc hl ht x).1, ← EReal.coe_add]
  exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩

end Finite

/-- The real Moreau envelope. Use `moreauEnvelopeValue` when finiteness is not known. -/
noncomputable def moreauEnvelope (f : H → EReal) (t : ℝ) (x : H) : ℝ :=
  (moreauEnvelopeValue f t x).toReal

/-- A nonempty closed convex set gives squared distance divided by twice the step.
This special case only needs a Hilbert space. -/
theorem moreauEnvelope_convexIndicator [CompleteSpace H] {S : Set H} (hne : S.Nonempty)
    (hcl : IsClosed S) (hc : Convex ℝ S) (ht : 0 < t) (x : H) :
    moreauEnvelope (convexIndicator S) t x = Metric.infDist x S ^ 2 / (2 * t) := by
  obtain ⟨p, hp, _⟩ := existsUnique_nearestPoint hne hcl hc x
  have he := moreauEnvelopeValue_eq_of_isMinOn
    ((isMinOn_proxObjective_convexIndicator_iff hne ht x p).mpr hp)
  obtain ⟨hp, hm⟩ := mem_minimizers_iff.mp hp
  have hd : Metric.infDist x S = dist x p := by
    refine le_antisymm (Metric.infDist_le_dist_of_mem hp) ((Metric.le_infDist hne).mpr ?_)
    intro y hy
    simpa only [halfSquaredDist, div_le_div_iff_of_pos_right (two_pos : (0 : ℝ) < 2),
      sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), dist_eq_norm, norm_sub_rev _ x] using
      isMinOn_iff.mp hm y hy
  rw [moreauEnvelope, he, proxObjective, convexIndicator_of_mem hp, zero_add, EReal.toReal_coe,
    halfSquaredDist, hd, dist_eq_norm, norm_sub_rev x p]
  ring

variable [FiniteDimensional ℝ H]

/-- Coercion of the real envelope recovers the exact infimum. -/
theorem coe_moreauEnvelope (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    (moreauEnvelope f t x : EReal) = moreauEnvelopeValue f t x := by
  obtain ⟨h₁, h₂⟩ := moreauEnvelopeValue_finite hf hc hl ht x
  exact EReal.coe_toReal h₁ h₂

/-- The real envelope evaluated at the unique proximal point of the subproblem. -/
theorem moreauEnvelope_eq (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    moreauEnvelope f t x = (f (prox f t x)).toReal + t⁻¹ * halfSquaredDist x (prox f t x) := by
  rw [← EReal.coe_eq_coe_iff, coe_moreauEnvelope hf hc hl ht,
    moreauEnvelopeValue_eq_proxObjective hf hc hl ht, proxObjective, EReal.coe_add,
    hf.coe_toReal (prox_mem_convexSubdiff hf hc hl ht x).1]

/-- The proximal residual supports the envelope and leaves at most a quadratic error. -/
theorem moreauEnvelope_bounds (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x y : H) :
    moreauEnvelope f t y - moreauEnvelope f t x - ⟪t⁻¹ • (x - prox f t x), y - x⟫ ∈
      Set.Icc 0 (t⁻¹ * halfSquaredDist x y) := by
  let p := prox f t x
  let q := prox f t y
  have hp := prox_mem_convexSubdiff hf hc hl ht x
  have hq := prox_mem_convexSubdiff hf hc hl ht y
  rw [Set.mem_Icc, moreauEnvelope_eq hf hc hl ht, moreauEnvelope_eq hf hc hl ht,
    halfSquaredDist, halfSquaredDist, halfSquaredDist, norm_sub_rev p x, norm_sub_rev q y,
    real_inner_smul_left]
  constructor
  · -- Support `f` at `p` and complete the square in the two residuals.
    have hs := hp.2.2 q
    rw [← hf.coe_toReal hp.1, ← hf.coe_toReal hq.1, ← EReal.coe_add, EReal.coe_le_coe_iff,
      real_inner_smul_left] at hs
    have hn := mul_nonneg (inv_pos.mpr ht).le (sq_nonneg ‖(x - p) - (y - q)‖)
    rw [norm_sub_sq_real] at hn
    have he : ⟪x - p, y - x⟫ = ⟪x - p, y - q⟫ + ⟪x - p, q - p⟫ - ‖x - p‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_right, ← inner_sub_right,
        sub_add_sub_cancel, sub_sub_sub_cancel_right]
    rw [he]
    linarith only [hs, hn]
  · -- The same `p` is an admissible competitor for the subproblem at `y`.
    have hm := isMinOn_univ_iff.mp ((prox_eq_iff_isMinOn hf hc hl ht y q).mp rfl) p
    rw [proxObjective, proxObjective, ← hf.coe_toReal hq.1, ← hf.coe_toReal hp.1,
      ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, halfSquaredDist, halfSquaredDist,
      norm_sub_rev q y, norm_sub_rev p y, show y - p = (x - p) + (y - x) by abel,
      norm_add_sq_real] at hm
    linarith only [hm]

/-- The supporting affine lower bound at each point implies convexity. -/
theorem convexOn_moreauEnvelope (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) : ConvexOn ℝ Set.univ (moreauEnvelope f t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  let z := a • x + b • y
  let g := t⁻¹ • (z - prox f t z)
  have he : a * ⟪g, x - z⟫ + b * ⟪g, y - z⟫ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, smul_sub, smul_sub,
      sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self, inner_zero_right]
  have hz := congrArg (fun c => c * moreauEnvelope f t z) hab
  simp only [smul_eq_mul]
  linarith only [mul_nonneg ha (moreauEnvelope_bounds hf hc hl ht z x).1,
    mul_nonneg hb (moreauEnvelope_bounds hf hc hl ht z y).1, he, hz]

/-- The gradient is the proximal residual divided by the step. -/
theorem hasGradientAt_moreauEnvelope (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    HasGradientAt (moreauEnvelope f t) (t⁻¹ • (x - prox f t x)) x := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  refine Metric.eventually_nhds_iff.mpr ⟨2 * t * ε, by positivity, fun y hy => ?_⟩
  rw [dist_eq_norm] at hy
  obtain ⟨hlow, hupp⟩ := moreauEnvelope_bounds hf hc hl ht x y
  rw [Real.norm_eq_abs, abs_of_nonneg hlow]
  refine hupp.trans ?_
  rw [inv_mul_le_iff₀ ht, halfSquaredDist]
  linarith only [mul_le_mul_of_nonneg_right hy.le (norm_nonneg (y - x))]

/-- Firm nonexpansiveness of the proximal map gives the sharp `1/t` gradient bound. -/
theorem lipschitzWith_gradient_moreauEnvelope (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (ht : 0 < t) :
    LipschitzWith (t⁻¹).toNNReal (gradient (moreauEnvelope f t)) := by
  have hp : IsFirmlyNonexpansive (prox f t) := by
    intro x y
    rw [real_inner_comm]
    exact prox_norm_sub_sq_le_inner hf hc hl ht x y
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [(hasGradientAt_moreauEnvelope hf hc hl ht x).gradient,
    (hasGradientAt_moreauEnvelope hf hc hl ht y).gradient, dist_eq_norm, dist_eq_norm,
    ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
    Real.coe_toNNReal _ (inv_pos.mpr ht).le]
  exact mul_le_mul_of_nonneg_left (by simpa using hp.id_sub.lipschitz.norm_sub_le x y)
    (inv_pos.mpr ht).le

/-- The envelope and the original function have exactly the same global minimizers. -/
theorem isMinOn_moreauEnvelope_iff (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (ht : 0 < t) (x : H) :
    IsMinOn (moreauEnvelope f t) Set.univ x ↔ IsMinOn f Set.univ x := by
  have hfix : prox f t x = x ↔ 0 ∈ convexSubdiff f x := by
    rw [prox_eq_iff hf hc hl ht, sub_self, smul_zero]
  rw [← zero_mem_convexSubdiff_iff hf x, ← hfix]
  constructor
  · intro hm
    have hg : t⁻¹ • (x - prox f t x) = 0 := by
      apply (inner_self_eq_zero (𝕜 := ℝ)).mp
      rw [← (hasGradientAt_moreauEnvelope hf hc hl ht x).fderiv_apply,
        (hm.isLocalMin Filter.univ_mem).fderiv_eq_zero]
      rfl
    exact (sub_eq_zero.mp ((smul_eq_zero.mp hg).resolve_left (inv_pos.mpr ht).ne')).symm
  · intro hp
    refine isMinOn_univ_iff.mpr fun y => ?_
    simpa [hp] using (moreauEnvelope_bounds hf hc hl ht x y).1

end Optimlib
