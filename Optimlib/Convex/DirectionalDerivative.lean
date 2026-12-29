module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Optimlib.Convex.Conjugate

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

namespace Optimlib

section DifferenceQuotient

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → EReal} {x d : E}

noncomputable def convexDirectionalDeriv (f : E → EReal) (x d : E) : EReal :=
  ⨅ t : ℝ, ⨅ _ : 0 < t, (f (x + t • d) - f x) / (t : EReal)

theorem convexDirectionalDeriv_le_div (f : E → EReal) (x d : E) {t : ℝ} (ht : 0 < t) :
    convexDirectionalDeriv f x d ≤ (f (x + t • d) - f x) / (t : EReal) :=
  iInf₂_le (f := fun (t : ℝ) (_ : 0 < t) => (f (x + t • d) - f x) / (t : EReal)) t ht

theorem convexDirectionalDeriv_zero (hf : IsProperFunction f) (hx : x ∈ effectiveDomain f) :
    convexDirectionalDeriv f x 0 = 0 := by
  refine le_antisymm ((convexDirectionalDeriv_le_div f x 0 zero_lt_one).trans ?_)
    (le_iInf₂ fun t _ => ?_) <;>
    simp only [smul_zero, add_zero, EReal.sub_self hx (hf.ne_bot x), EReal.zero_div, le_refl]

theorem monotoneOn_convexDifferenceQuotient (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ effectiveDomain f) (d : E) :
    MonotoneOn (fun t : ℝ => (f (x + t • d) - f x) / (t : EReal)) (Ioi 0) := by
  intro s hs t ht hst
  refine EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_
  have hiff (a : ℝ) (ha : 0 < a) :
      (f (x + a • d) - f x) / (a : EReal) ≤ (r : EReal) ↔
        (x, (f x).toReal) + a • (d, r) ∈ realEpigraph f := by
    rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr ha) (EReal.coe_ne_top a),
      EReal.sub_le_iff_le_add (.inl (hf.ne_bot x)) (.inl hx), add_comm _ (f x)]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_realEpigraph, EReal.coe_add,
      EReal.coe_mul, hf.coe_toReal hx]
  have hp : (x, (f x).toReal) ∈ realEpigraph f := (hf.coe_toReal hx).ge
  have hst' : s / t ∈ Icc (0 : ℝ) 1 :=
    ⟨(div_pos hs ht).le, (div_le_one ht).mpr hst⟩
  apply (hiff s hs).mpr
  simpa only [smul_smul, div_mul_cancel₀ _ (ne_of_gt ht)] using
    hc.add_smul_mem hp ((hiff t ht).mp hr.le) hst'

theorem tendsto_convexDirectionalDeriv (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hx : x ∈ effectiveDomain f) (d : E) :
    Tendsto (fun t : ℝ => (f (x + t • d) - f x) / (t : EReal))
      (𝓝[>] 0) (𝓝 (convexDirectionalDeriv f x d)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ha.trans_le (convexDirectionalDeriv_le_div f x d ht)
  · obtain ⟨t, ht⟩ := iInf_lt_iff.mp hb
    obtain ⟨ht, hlt⟩ := iInf_lt_iff.mp ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht)] with s hs hst
    exact (monotoneOn_convexDifferenceQuotient hf hc hx d hs ht hst).trans_lt hlt

theorem coe_le_convexDirectionalDeriv_iff (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f) {r : ℝ} :
    (r : EReal) ≤ convexDirectionalDeriv f x d ↔
      ∀ t : ℝ, 0 < t → f x + ↑(t * r) ≤ f (x + t • d) := by
  rw [convexDirectionalDeriv, le_iInf₂_iff]
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [EReal.le_div_iff_mul_le (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
    EReal.le_sub_iff_add_le (.inl (hf.ne_bot x)) (.inl hx), add_comm _ (f x),
    mul_comm t r, EReal.coe_mul]

end DifferenceQuotient

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {x u : H}

theorem mem_convexSubdiff_iff_le_convexDirectionalDeriv (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f) :
    u ∈ convexSubdiff f x ↔ ∀ d, (⟪u, d⟫ : EReal) ≤ convexDirectionalDeriv f x d := by
  simp only [coe_le_convexDirectionalDeriv_iff hf hx]
  constructor
  · intro hu d t _
    simpa only [add_sub_cancel_left, real_inner_smul_right] using hu.2.2 (x + t • d)
  · intro h
    refine ⟨hx, hf.ne_bot x, fun y => ?_⟩
    simpa only [one_mul, one_smul, add_sub_cancel] using h (y - x) 1 zero_lt_one

theorem isMinOn_univ_iff_convexDirectionalDeriv_nonneg (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f) :
    IsMinOn f univ x ↔ ∀ d, 0 ≤ convexDirectionalDeriv f x d := by
  rw [← zero_mem_convexSubdiff_iff hf, mem_convexSubdiff_iff_le_convexDirectionalDeriv hf hx]
  simp only [inner_zero_left, EReal.coe_zero]

end Optimlib
