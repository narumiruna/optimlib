module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Convex.EpsilonSubdiff
public import Optimlib.Convex.PartialMinimization

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Optimlib.Convex.Differentiability

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} {F : WithLp 2 (H × K) → EReal} {b : H} {x : K}

noncomputable def marginal (F : WithLp 2 (H × K) → EReal) (b : H) : EReal :=
  ⨅ x : K, F (WithLp.toLp 2 (b, x))

theorem marginal_le (F : WithLp 2 (H × K) → EReal) (b : H) (x : K) :
    marginal F b ≤ F (WithLp.toLp 2 (b, x)) :=
  iInf_le (fun z => F (WithLp.toLp 2 (b, z))) x

theorem marginal_add_convexIndicator (f : H × K → ℝ) (C : Set (H × K)) :
    marginal (fun p : WithLp 2 (H × K) => (f p.ofLp : EReal) + convexIndicator C p.ofLp) =
      partialValue f C := by
  funext b
  unfold marginal partialValue optimalValue
  refine iInf_congr fun x => ?_
  by_cases h : (b, x) ∈ C <;> simp [h]

theorem marginal_eq_top_iff : marginal F b = ⊤ ↔ ∀ x : K, F (WithLp.toLp 2 (b, x)) = ⊤ :=
  iInf_eq_top

theorem marginal_eq_bot_iff :
    marginal F b = ⊥ ↔ ∀ r : ℝ, ∃ x : K, F (WithLp.toLp 2 (b, x)) < (r : EReal) := by
  simp only [← iInf_lt_iff, marginal]
  refine ⟨fun h r => h ▸ EReal.bot_lt_coe r, fun h => eq_bot_iff.mpr ?_⟩
  exact EReal.le_of_forall_lt_iff_le.mp fun r _ => (h r).le

theorem isProperFunction_marginal_iff : IsProperFunction (marginal F) ↔
    (∃ (b : H) (x : K), F (WithLp.toLp 2 (b, x)) ≠ ⊤) ∧
    ∀ b : H, ∃ r : ℝ, ∀ x : K, (r : EReal) ≤ F (WithLp.toLp 2 (b, x)) := by
  rw [show IsProperFunction (marginal F) ↔ (effectiveDomain (marginal F)).Nonempty ∧
      ∀ b, marginal F b ≠ ⊥ from ⟨fun h => ⟨h.nonempty, h.ne_bot⟩, fun h => ⟨h.2, h.1⟩⟩]
  simp only [Set.Nonempty, mem_effectiveDomain, ne_eq, marginal_eq_top_iff,
    marginal_eq_bot_iff, not_forall, not_exists, not_lt]

private theorem mem_realEpigraph_marginal_iff {t : ℝ} :
    (b, t) ∈ realEpigraph (marginal F) ↔
      ∀ ε : ℝ, 0 < ε → ∃ x : K, F (WithLp.toLp 2 (b, x)) < ↑(t + ε) := by
  simp only [mem_realEpigraph, ← iInf_lt_iff, marginal]
  refine ⟨fun h ε hε => h.trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right _ hε)), ?_⟩
  intro h
  apply EReal.le_of_forall_lt_iff_le.mp
  intro r hr
  simpa using (h (r - t) (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hr))).le

theorem convex_realEpigraph_marginal [AddCommGroup H] [AddCommGroup K]
    [Module ℝ H] [Module ℝ K] (hc : Convex ℝ (realEpigraph F)) :
    Convex ℝ (realEpigraph (marginal F)) := by
  rintro ⟨b, t⟩ hb ⟨c, s⟩ hc' α β hα hβ hsum
  apply mem_realEpigraph_marginal_iff.mpr
  intro ε hε
  obtain ⟨x, hx⟩ := mem_realEpigraph_marginal_iff.mp hb (ε / 2) (half_pos hε)
  obtain ⟨z, hz⟩ := mem_realEpigraph_marginal_iff.mp hc' (ε / 2) (half_pos hε)
  have h := hc (x := (WithLp.toLp 2 (b, x), t + ε / 2))
    (y := (WithLp.toLp 2 (c, z), s + ε / 2)) hx.le hz.le hα hβ hsum
  refine ⟨α • x + β • z, lt_of_le_of_lt (mem_realEpigraph.mp h) (EReal.coe_lt_coe_iff.mpr ?_)⟩
  change α • (t + ε / 2) + β • (s + ε / 2) < α • t + β • s + ε
  rw [smul_add, smul_add, add_add_add_comm, Convex.combo_self hsum]
  exact add_lt_add_right (half_lt_self hε) _

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] {y : H}

section Product

variable [NormedAddCommGroup K] [InnerProductSpace ℝ K]

theorem fenchelConjugate_marginal (F : WithLp 2 (H × K) → EReal) (y : H) :
    fenchelConjugate (marginal F) y = fenchelConjugate F (WithLp.toLp 2 (y, (0 : K))) := by
  have he (r : ℝ) : fenchelConjugate (marginal F) y ≤ (r : EReal) ↔
      fenchelConjugate F (WithLp.toLp 2 (y, (0 : K))) ≤ (r : EReal) := by
    rw [fenchelConjugate_le_coe_iff, fenchelConjugate_le_coe_iff]
    simp only [marginal, le_iInf_iff, WithLp.prod_inner_apply, inner_zero_left, add_zero]
    exact ⟨fun h p => h p.fst p.snd, fun h b x => h (WithLp.toLp 2 (b, x))⟩
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => (he r).mpr hr.le)
    (EReal.le_of_forall_lt_iff_le.mp fun r hr => (he r).mp hr.le)

theorem mem_convexSubdiff_marginal_iff (hx : F (WithLp.toLp 2 (b, x)) = marginal F b) :
    y ∈ convexSubdiff (marginal F) b ↔
      WithLp.toLp 2 (y, (0 : K)) ∈ convexSubdiff F (WithLp.toLp 2 (b, x)) := by
  simp only [mem_convexSubdiff, hx, WithLp.prod_inner_apply, WithLp.ofLp_sub,
    Prod.fst_sub, inner_zero_left, add_zero]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact ⟨fun h p => (h p.fst).trans (marginal_le F p.fst p.snd),
    fun h c => le_iInf fun z => h (WithLp.toLp 2 (c, z))⟩

theorem mem_epsilonSubdiff_of_mem_marginal {ε δ : ℝ}
    (hx : F (WithLp.toLp 2 (b, x)) ≤ marginal F b + δ)
    (hy : y ∈ epsilonSubdiff (marginal F) b ε) :
    WithLp.toLp 2 (y, (0 : K)) ∈ epsilonSubdiff F (WithLp.toLp 2 (b, x)) (ε + δ) := by
  refine ⟨ne_top_of_le_ne_top (EReal.add_ne_top hy.1 (EReal.coe_ne_top _)) hx,
    ne_bot_of_le_ne_bot hy.2.1 (marginal_le F b x), fun p => ?_⟩
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub,
    inner_zero_left, add_zero, EReal.coe_add]
  refine (add_le_add_left hx _).trans ?_
  rw [add_right_comm, ← add_assoc]
  exact add_le_add_left ((hy.2.2 p.fst).trans (add_le_add_left (marginal_le F p.fst p.snd) _)) _

end Product

theorem hasGradientAt_marginal [FiniteDimensional ℝ H]
    (hm : IsProperFunction (marginal F)) (hc : Convex ℝ (realEpigraph (marginal F)))
    (hb : b ∈ interior (effectiveDomain (marginal F)))
    (hx : F (WithLp.toLp 2 (b, x)) = marginal F b)
    (hfin : ∀ᶠ c in 𝓝 b, F (WithLp.toLp 2 (c, x)) ≠ ⊤)
    (hd : HasGradientAt (fun c => (F (WithLp.toLp 2 (c, x))).toReal) y b) :
    HasGradientAt (fun c => (marginal F c).toReal) y b := by
  apply (hasGradientAt_iff_convexSubdiff_eq_singleton hm hc hb).mpr
  refine eq_singleton_iff_nonempty_unique_mem.mpr
    ⟨convexSubdiff_nonempty_of_mem_intrinsicInterior hm hc (interior_subset_intrinsicInterior hb),
      fun v hv => ?_⟩
  let L := InnerProductSpace.toDual ℝ H v
  have hmin : IsLocalMin ((fun c => (F (WithLp.toLp 2 (c, x))).toReal) - ⇑L) b := by
    filter_upwards [hfin] with c hct
    have h := (hv.2.2 c).trans ((marginal_le F c x).trans (EReal.le_coe_toReal hct))
    rw [← hm.coe_toReal (interior_subset hb), ← EReal.coe_add, EReal.coe_le_coe_iff,
      inner_sub_right] at h
    simp only [Pi.sub_apply, hx, L, InnerProductSpace.toDual_apply_apply]
    linarith only [h]
  exact (InnerProductSpace.toDual ℝ H).injective
    (sub_eq_zero.mp (hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.sub L.hasFDerivAt))).symm

end Optimlib
