module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.Polar
public import Optimlib.Cone.Moreau
public import Optimlib.Convex.Conjugate
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

section Gauge

variable {E : Type*}

noncomputable def extendedGauge [SMul ℝ E] (C : Set E) (x : E) : EReal :=
  ⨅ r : ℝ, ⨅ (_ : 0 < r ∧ x ∈ r • C), (r : EReal)

theorem extendedGauge_le_of_mem [SMul ℝ E] {C : Set E} {x : E} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ r • C) : extendedGauge C x ≤ (r : EReal) :=
  iInf₂_le (f := fun (r : ℝ) _ => (r : EReal)) r ⟨hr, hx⟩

theorem extendedGauge_nonneg [SMul ℝ E] (C : Set E) (x : E) : 0 ≤ extendedGauge C x :=
  le_iInf₂ fun _ h => EReal.coe_nonneg.mpr h.1.le

theorem extendedGauge_eq_top_iff [SMul ℝ E] {C : Set E} {x : E} :
    extendedGauge C x = ⊤ ↔ ∀ r : ℝ, 0 < r → x ∉ r • C := by
  refine ⟨fun h r hr hx => ?_, fun h => top_unique (le_iInf₂ fun r hr => (h r hr.1 hr.2).elim)⟩
  exact EReal.coe_ne_top r (top_unique (h ▸ extendedGauge_le_of_mem hr hx))

variable [AddCommGroup E] [Module ℝ E] {C : Set E}

theorem extendedGauge_zero (h₀ : 0 ∈ C) : extendedGauge C 0 = 0 := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_) (extendedGauge_nonneg _ _)
  exact extendedGauge_le_of_mem (EReal.coe_pos.mp hr) ⟨0, h₀, smul_zero r⟩

theorem extendedGauge_eq_gauge (ha : Absorbent ℝ C) (x : E) :
    extendedGauge C x = (gauge C x : EReal) := by
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
    (le_iInf₂ fun _ h => EReal.coe_le_coe (gauge_le_of_mem h.1.le h.2))
  obtain ⟨t, ht, htr, hx⟩ := exists_lt_of_gauge_lt ha (EReal.coe_lt_coe_iff.mp hr)
  exact (extendedGauge_le_of_mem ht hx).trans (EReal.coe_le_coe htr.le)

end Gauge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H} {u : H}

def oneSidedPolar (C : Set H) : Set H := {u | ∀ x ∈ C, ⟪u, x⟫ ≤ 1}

theorem mem_oneSidedPolar : u ∈ oneSidedPolar C ↔ ∀ x ∈ C, ⟪u, x⟫ ≤ 1 := Iff.rfl

theorem zero_mem_oneSidedPolar (C : Set H) : 0 ∈ oneSidedPolar C := fun _ _ => by simp

private theorem oneSidedPolar_eq_iInter (C : Set H) :
    oneSidedPolar C = ⋂ x ∈ C, {u | ⟪x, u⟫ ≤ 1} := by
  ext u
  simp only [mem_oneSidedPolar, mem_iInter, mem_ofPred_eq, real_inner_comm u]

theorem isClosed_oneSidedPolar (C : Set H) : IsClosed (oneSidedPolar C) := by
  rw [oneSidedPolar_eq_iInter]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem convex_oneSidedPolar (C : Set H) : Convex ℝ (oneSidedPolar C) := by
  rw [oneSidedPolar_eq_iInter]
  exact convex_iInter fun x => convex_iInter fun _ => convex_halfSpace_le (innerₗ H x).isLinear 1

theorem oneSidedPolar_eq_polar_of_symmetric (hs : ∀ x ∈ C, -x ∈ C) :
    oneSidedPolar C = (innerₗ H).polar C := by
  ext u
  simp only [mem_oneSidedPolar, LinearMap.polar_mem_iff, innerₗ_apply_apply, Real.norm_eq_abs,
    real_inner_comm u, abs_le]
  refine ⟨fun h x hx => ⟨?_, h x hx⟩, fun h x hx => (h x hx).2⟩
  simpa only [inner_neg_right, neg_le] using h (-x) (hs x hx)

variable [CompleteSpace H]

theorem oneSidedPolar_eq_conePolar (K : ProperCone ℝ H) :
    oneSidedPolar (K : Set H) = (conePolar (K : Set H) : Set H) := by
  ext u
  rw [SetLike.mem_coe, mem_conePolar, mem_oneSidedPolar]
  refine ⟨fun h x hx => ?_, fun h x hx => (h x hx).trans zero_le_one⟩
  by_contra! hpos
  have hle := h _ (K.smul_mem hx (inv_pos.mpr (half_pos hpos)).le)
  rw [real_inner_smul_right, inv_mul_le_iff₀ (half_pos hpos), mul_one] at hle
  exact (half_lt_self hpos).not_ge hle

theorem oneSidedPolar_oneSidedPolar (C : Set H) :
    oneSidedPolar (oneSidedPolar C) = closure (convexHull ℝ (insert 0 C)) := by
  refine le_antisymm ?_ (closure_minimal (convexHull_min ?_ (convex_oneSidedPolar _))
    (isClosed_oneSidedPolar _))
  · intro x hx
    by_contra hout
    obtain ⟨f, b, hf, hb⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (insert 0 C)).closure isClosed_closure hout
    have hlt (y : H) (hy : y ∈ insert 0 C) : f y < b :=
      hf y (subset_closure (subset_convexHull ℝ _ hy))
    have hb₀ : 0 < b := by simpa using hlt 0 (mem_insert_self _ _)
    let u := b⁻¹ • (InnerProductSpace.toDual ℝ H).symm f
    have hu (y : H) : ⟪u, y⟫ ≤ 1 ↔ f y ≤ b := by
      simp only [u, real_inner_smul_left, InnerProductSpace.toDual_symm_apply,
        inv_mul_le_iff₀ hb₀, mul_one]
    have hmem : u ∈ oneSidedPolar C := fun y hy =>
      (hu y).mpr (hlt y (mem_insert_of_mem _ hy)).le
    exact hb.not_ge ((hu x).mp (by rw [real_inner_comm]; exact hx u hmem))
  · refine insert_subset (zero_mem_oneSidedPolar _) fun x hx u hu => ?_
    rw [real_inner_comm]
    exact hu x hx

theorem extendedGauge_eq_supportFunction_oneSidedPolar (hc : Convex ℝ C) (hcl : IsClosed C)
    (h₀ : 0 ∈ C) : extendedGauge C = supportFunction (oneSidedPolar C) := by
  funext x
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_) ?_
  · have hlt (u : H) (hu : u ∈ oneSidedPolar C) : ⟪x, u⟫ < r :=
      EReal.coe_lt_coe_iff.mp ((le_iSup₂ (f := fun v _ => (⟪x, v⟫ : EReal)) u hu).trans_lt hr)
    have hpos : 0 < r := by simpa using hlt 0 (zero_mem_oneSidedPolar C)
    apply extendedGauge_le_of_mem hpos
    rw [mem_smul_set_iff_inv_smul_mem₀ hpos.ne']
    have heq := oneSidedPolar_oneSidedPolar C
    rw [insert_eq_of_mem h₀, hc.convexHull_eq, hcl.closure_eq] at heq
    rw [← heq]
    intro u hu
    rw [real_inner_smul_left, inv_mul_le_iff₀ hpos, mul_one]
    exact (hlt u hu).le
  · refine le_iInf₂ fun r h => iSup₂_le fun u hu => EReal.coe_le_coe ?_
    obtain ⟨hr, y, hy, rfl⟩ := h
    rw [real_inner_smul_left, real_inner_comm]
    exact mul_le_of_le_one_right hr.le (hu y hy)

end Optimlib
