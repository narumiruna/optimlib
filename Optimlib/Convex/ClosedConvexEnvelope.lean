module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Topology.Algebra.ContinuousAffineMap
public import Optimlib.Convex.ConjugateClosed

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f g : H → EReal}

theorem biconjugate_mono (h : f ≤ g) :
    fenchelConjugate (fenchelConjugate f) ≤ fenchelConjugate (fenchelConjugate g) := by
  have anti : Antitone (fenchelConjugate (H := H)) := fun _ _ hab u =>
    iSup_mono fun y => EReal.sub_le_sub le_rfl (hab y)
  exact anti (anti h)

variable [FiniteDimensional ℝ H]

theorem biconjugate_eq_iSup_affine_minorants (hf : IsProperFunction f) (x : H) :
    fenchelConjugate (fenchelConjugate f) x =
      ⨆ a : H →ᴬ[ℝ] ℝ, ⨆ (_ : ∀ y, (a y : EReal) ≤ f y), (a x : EReal) := by
  apply le_antisymm
  · apply iSup_le
    intro u
    by_cases hu : fenchelConjugate f u = ⊤
    · rw [hu, EReal.sub_top]
      exact bot_le
    let b := (fenchelConjugate f u).toReal
    have hb : (b : EReal) = fenchelConjugate f u :=
      EReal.coe_toReal hu (hf.fenchelConjugate_ne_bot u)
    let a := (innerSL ℝ u).toContinuousAffineMap - ContinuousAffineMap.const ℝ H b
    have ha : ∀ y, (a y : EReal) ≤ f y := fenchelConjugate_le_coe_iff.mp hb.ge
    refine le_iSup₂_of_le a ha ?_
    change (⟪x, u⟫ : EReal) - fenchelConjugate f u ≤ ↑(⟪u, x⟫ - b)
    rw [real_inner_comm, EReal.coe_sub, hb]
  refine iSup₂_le fun a ha => ?_
  let u := (InnerProductSpace.toDual ℝ H).symm a.contLinear
  have he (y : H) : ⟪u, y⟫ - -a 0 = a y := by
    have h : a.contLinear (y - 0) = a y - a 0 := a.contLinear_apply_vsub y 0
    rw [sub_zero] at h
    rw [InnerProductSpace.toDual_symm_apply, h, sub_neg_eq_add, sub_add_cancel]
  have hu : fenchelConjugate f u ≤ (↑(-a 0) : EReal) :=
    fenchelConjugate_le_coe_iff.mpr fun y => by rw [he]; exact ha y
  rw [← he x, EReal.coe_sub, real_inner_comm]
  exact (EReal.sub_le_sub le_rfl hu).trans (inner_sub_le_fenchelConjugate _ u x)

theorem IsProperFunction.biconjugate (hf : IsProperFunction f)
    (hm : ∃ a : H →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y) :
    IsProperFunction (Optimlib.fenchelConjugate (Optimlib.fenchelConjugate f)) := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨x, hx⟩ := hf.nonempty
  refine ⟨fun y => ?_, x, ne_top_of_le_ne_top hx (fenchelConjugate_fenchelConjugate_le hf x)⟩
  rw [biconjugate_eq_iSup_affine_minorants hf]
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot (a y)) (le_iSup₂_of_le a ha le_rfl)

theorem biconjugate_idempotent (hf : IsProperFunction f)
    (hm : ∃ a : H →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y) :
    fenchelConjugate (fenchelConjugate (fenchelConjugate (fenchelConjugate f))) =
      fenchelConjugate (fenchelConjugate f) :=
  fenchelMoreau (hf.biconjugate hm) (convex_realEpigraph_fenchelConjugate _)
    (lowerSemicontinuous_fenchelConjugate _)

omit [FiniteDimensional ℝ H] in
private theorem exists_affine_minorant_of_notMem_closedConvexHull (hf : IsProperFunction f)
    (hm : ∃ a : H →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y)
    {x : H} {r : ℝ} (hp : (x, r) ∉ closedConvexHull ℝ (realEpigraph f)) :
    ∃ a : H →ᴬ[ℝ] ℝ, (∀ y, (a y : EReal) ≤ f y) ∧ r < a x := by
  obtain ⟨F, b, hF, hb⟩ := geometric_hahn_banach_closed_point convex_closedConvexHull
    isClosed_closedConvexHull hp
  have hsep (y : H) (t : ℝ) (ht : f y ≤ (t : EReal)) : F (y, t) < b :=
    hF _ (subset_closedConvexHull ht)
  let d := -F (0, 1)
  have he (y : H) (t : ℝ) : F (y, t) = F (y, 0) - d * t := by
    have heq : (y, t) = (y, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) := by simp
    rw [heq, map_add, map_smul, smul_eq_mul]
    unfold d
    ring
  have hd : 0 ≤ d := by
    obtain ⟨y, hy⟩ := hf.nonempty
    obtain ⟨s, hs⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hy
    by_contra! hneg
    let t := (b - F (y, s)) / -d
    have ht : 0 < t := div_pos (sub_pos.mpr (hsep y s hs)) (neg_pos.mpr hneg)
    have h := hsep y (s + t) ((mem_realEpigraph.mp hs).trans
      (EReal.coe_le_coe (le_add_of_nonneg_right ht.le)))
    have ht' : t * -d = b - F (y, s) := div_mul_cancel₀ _ (neg_ne_zero.mpr hneg.ne)
    rw [he] at h ht'
    linarith only [h, ht']
  obtain ⟨a, ha⟩ := hm
  obtain ⟨ε, hε, hgap⟩ := exists_pos_mul_lt (sub_pos.mpr hb) (r - a x)
  let L := (F.comp (ContinuousLinearMap.inl ℝ H ℝ)).toContinuousAffineMap
  let A := (d + ε)⁻¹ • (L - ContinuousAffineMap.const ℝ H b + ε • a)
  have hA (y : H) (t : ℝ) : A y ≤ t ↔ F (y, t) - b ≤ (t - a y) * ε := by
    change (d + ε)⁻¹ * (F (y, 0) - b + ε * a y) ≤ t ↔ _
    rw [inv_mul_le_iff₀ (add_pos_of_nonneg_of_pos hd hε), he y t]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨A, fun y => EReal.le_of_forall_lt_iff_le.mp fun t ht => ?_,
    lt_of_not_ge fun h => hgap.not_ge ((hA x r).mp h)⟩
  apply EReal.coe_le_coe
  rw [hA]
  exact (sub_nonpos.mpr (hsep y t ht.le).le).trans
    (mul_nonneg (sub_nonneg.mpr (EReal.coe_le_coe_iff.mp ((ha y).trans ht.le))) hε.le)

theorem realEpigraph_biconjugate (hf : IsProperFunction f)
    (hm : ∃ a : H →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y) :
    realEpigraph (fenchelConjugate (fenchelConjugate f)) =
      closure (convexHull ℝ (realEpigraph f)) := by
  rw [← closedConvexHull_eq_closure_convexHull]
  refine Set.Subset.antisymm ?_ (closedConvexHull_min (fun p hp =>
    (fenchelConjugate_fenchelConjugate_le hf p.1).trans hp)
    (convex_realEpigraph_fenchelConjugate _)
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mp (lowerSemicontinuous_fenchelConjugate _)))
  rintro ⟨x, r⟩ hx
  by_contra hp
  obtain ⟨a, ha, hax⟩ := exists_affine_minorant_of_notMem_closedConvexHull hf hm hp
  change fenchelConjugate (fenchelConjugate f) x ≤ (r : EReal) at hx
  rw [biconjugate_eq_iSup_affine_minorants hf] at hx
  exact hax.not_ge (EReal.coe_le_coe_iff.mp (iSup₂_le_iff.mp hx a ha))

theorem isGreatest_biconjugate (hf : IsProperFunction f)
    (hm : ∃ a : H →ᴬ[ℝ] ℝ, ∀ y, (a y : EReal) ≤ f y) :
    IsGreatest {g : H → EReal | g ≤ f ∧ LowerSemicontinuous g ∧ Convex ℝ (realEpigraph g)}
      (fenchelConjugate (fenchelConjugate f)) := by
  refine ⟨⟨fenchelConjugate_fenchelConjugate_le hf, lowerSemicontinuous_fenchelConjugate _,
    convex_realEpigraph_fenchelConjugate _⟩, ?_⟩
  rintro g ⟨hg, hl, hc⟩ x
  have h : realEpigraph (fenchelConjugate (fenchelConjugate f)) ⊆ realEpigraph g := by
    rw [realEpigraph_biconjugate hf hm]
    exact closure_minimal (convexHull_min (fun p hp => (hg p.1).trans hp) hc)
      (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl)
  exact EReal.le_of_forall_lt_iff_le.mp fun r hr => h (a := (x, r)) hr.le

end Optimlib
