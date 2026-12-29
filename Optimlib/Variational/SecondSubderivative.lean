/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.EpiConvergence

/-!
# Second subderivatives

At a finite base value, take the joint lower limit of the second difference quotient
as the positive step vanishes and the direction varies. Twice epi-differentiability
requires recovery along every prescribed sequence of steps, not just a subsequence.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The second difference quotient relative to `v`, used at positive steps `t`.
The denominator `t² / 2` gives the second derivative rather than the quadratic coefficient. -/
noncomputable def secondDifferenceQuotient (f : H → EReal) (x v : H)
    (_hx : f x ≠ ⊤ ∧ f x ≠ ⊥) (t : ℝ) (w : H) : EReal :=
  (f (x + t • w) - f x - ((t * ⟪v, w⟫ : ℝ) : EReal)) / ((t ^ 2 / 2 : ℝ) : EReal)

/-- The second subderivative at `x` for `v` is a joint lower limit in step and direction. -/
noncomputable def secondSubderivative (f : H → EReal) (x v : H)
    (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) (w : H) : EReal :=
  liminf (fun p : ℝ × H => secondDifferenceQuotient f x v hx p.1 p.2) (𝓝[>] 0 ×ˢ 𝓝 w)

/-- Twice epi-differentiability at `x` for `v` tests all positive null sequences. -/
def IsTwiceEpiDifferentiableAt (f : H → EReal) (x v : H) (hx : f x ≠ ⊤ ∧ f x ≠ ⊥) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[>] 0) →
    EpiConverges (fun n => secondDifferenceQuotient f x v hx (t n)) (secondSubderivative f x v hx)

variable {f : H → EReal} {x v w : H} {hx : f x ≠ ⊤ ∧ f x ≠ ⊥}

private theorem quotient_div_smul {c : ℝ} (hc : 0 < c) (t : ℝ) (u : H) :
    secondDifferenceQuotient f x v hx (t / c) (c • u) =
      ((c ^ 2 : ℝ) : EReal) * secondDifferenceQuotient f x v hx t u := by
  have hinv : ((t / c) ^ 2 / 2)⁻¹ = c ^ 2 * (t ^ 2 / 2)⁻¹ := by
    rw [inv_div, inv_div, div_pow, div_div_eq_mul_div, ← mul_div_assoc, mul_comm (2 : ℝ)]
  unfold secondDifferenceQuotient
  rw [smul_smul, div_mul_cancel₀ t hc.ne', real_inner_smul_right, ← mul_assoc,
    div_mul_cancel₀ t hc.ne', EReal.div_eq_inv_mul, EReal.div_eq_inv_mul,
    ← EReal.coe_inv, hinv, EReal.coe_mul, EReal.coe_inv, mul_assoc]

/-- Positive quadratic homogeneity holds even if the second subderivative is infinite. -/
theorem secondSubderivative_smul (f : H → EReal) (x v : H) (hx : f x ≠ ⊤ ∧ f x ≠ ⊥)
    (w : H) {c : ℝ} (hc : 0 < c) :
    secondSubderivative f x v hx (c • w) = ((c ^ 2 : ℝ) : EReal) * secondSubderivative f x v hx w := by
  -- The change of variables `(t, u) ↦ (t / c, c • u)` preserves positive steps.
  have ht : map (fun t : ℝ => t / c) (𝓝[>] 0) = 𝓝[>] 0 := by
    let e := OrderIso.divRight₀ c hc
    have he : e 0 = 0 := zero_div _
    refine (e.toHomeomorph.isEmbedding.map_nhdsWithin_eq (Set.Ioi 0) 0).trans ?_
    rw [OrderIso.coe_toHomeomorph, e.image_Ioi, he]
  have hu : map (fun u : H => c • u) (𝓝 w) = 𝓝 (c • w) :=
    (Homeomorph.smulOfNeZero c hc.ne').map_nhds_eq w
  have hm := prod_map_map_eq.symm.trans (congrArg₂ (· ×ˢ ·) ht hu)
  unfold secondSubderivative
  rw [← hm, ← liminf_comp, ← EReal.liminf_const_mul_of_nonneg_of_ne_top
    (EReal.coe_nonneg.mpr (sq_nonneg c)) (EReal.coe_ne_top _)]
  exact liminf_congr (.of_forall fun p => quotient_div_smul hc p.1 p.2)

/-- Along any vanishing positive steps and convergent directions, the lower estimate
follows from the joint lower limit, without twice epi-differentiability. -/
theorem secondSubderivative_le_liminf {ι : Type*} {l : Filter ι} {t : ι → ℝ} {u : ι → H}
    (ht : Tendsto t l (𝓝[>] 0)) (hu : Tendsto u l (𝓝 w)) :
    secondSubderivative f x v hx w ≤
      liminf (fun i => secondDifferenceQuotient f x v hx (t i) (u i)) l :=
  (ht.prodMk hu).liminf_le_liminf_comp
    (u := fun p : ℝ × H => secondDifferenceQuotient f x v hx p.1 p.2)

/-- For prescribed steps, epi-convergence is equivalent to recovery of the upper bound. -/
theorem epiConverges_secondDifferenceQuotient_iff {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) :
    EpiConverges (fun n => secondDifferenceQuotient f x v hx (t n)) (secondSubderivative f x v hx) ↔
      ∀ w, ∃ u : ℕ → H, Tendsto u atTop (𝓝 w) ∧
        limsup (fun n => secondDifferenceQuotient f x v hx (t n) (u n)) atTop ≤
          secondSubderivative f x v hx w :=
  epiConverges_jointLiminf_iff (secondDifferenceQuotient f x v hx) ht

/-- Twice epi-differentiability is equivalent to recovery of the exact value in every
direction along every prescribed positive null sequence, including at infinite values. -/
theorem isTwiceEpiDifferentiableAt_iff_recovery : IsTwiceEpiDifferentiableAt f x v hx ↔
    ∀ t : ℕ → ℝ, Tendsto t atTop (𝓝[>] 0) → ∀ w, ∃ u : ℕ → H, Tendsto u atTop (𝓝 w) ∧
      Tendsto (fun n => secondDifferenceQuotient f x v hx (t n) (u n)) atTop
        (𝓝 (secondSubderivative f x v hx w)) := by
  constructor
  · exact fun h t ht => (h t ht).recovery
  intro h t ht
  refine (epiConverges_secondDifferenceQuotient_iff ht).mpr fun w => ?_
  obtain ⟨u, hu, hq⟩ := h t ht w
  exact ⟨u, hu, hq.limsup_eq.le⟩

end Optimlib
