module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Optimlib.Convex.RecessionFunction

@[expose] public section

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {C : Set H} {x : H}

theorem supportFunction_le_coe_iff {U : Set H} {x : H} {b : ℝ} :
    supportFunction U x ≤ (b : EReal) ↔ ∀ a ∈ U, ⟪a, x⟫ ≤ b := by
  simp only [supportFunction, iSup₂_le_iff, EReal.coe_le_coe_iff, real_inner_comm x]

theorem inner_le_supportFunction (hx : x ∈ C) (u : H) :
    (⟪u, x⟫ : EReal) ≤ supportFunction C u :=
  le_iSup₂ (f := fun y _ => (⟪u, y⟫ : EReal)) x hx

@[simp] theorem supportFunction_empty (u : H) : supportFunction ∅ u = ⊥ := by
  simp [supportFunction]

theorem supportFunction_zero (hne : C.Nonempty) : supportFunction C 0 = 0 := by
  obtain ⟨x, hx⟩ := hne
  refine le_antisymm (iSup₂_le fun _ _ => by simp) ?_
  simpa using inner_le_supportFunction hx 0

theorem supportFunction_smul (hne : C.Nonempty) {t : ℝ} (ht : 0 ≤ t) (u : H) :
    supportFunction C (t • u) = (t : EReal) * supportFunction C u := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [supportFunction_zero hne]
  have ht' := EReal.coe_pos.mpr ht
  refine le_antisymm (iSup₂_le fun x hx => ?_) ?_
  · rw [real_inner_smul_left, EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFunction hx _) ht'.le
  rw [mul_comm, ← EReal.le_div_iff_mul_le ht' (EReal.coe_ne_top _)]
  refine iSup₂_le fun x hx => ?_
  rw [EReal.le_div_iff_mul_le ht' (EReal.coe_ne_top _), mul_comm, ← EReal.coe_mul,
    ← real_inner_smul_left]
  exact inner_le_supportFunction hx _

theorem supportFunction_add_le (C : Set H) (u v : H) :
    supportFunction C (u + v) ≤ supportFunction C u + supportFunction C v := by
  refine iSup₂_le fun x hx => ?_
  rw [inner_add_left, EReal.coe_add]
  exact add_le_add (inner_le_supportFunction hx _) (inner_le_supportFunction hx _)

theorem supportFunction_add (C D : Set H) (u : H) :
    supportFunction (C + D) u = supportFunction C u + supportFunction D u := by
  refine le_antisymm (iSup₂_le fun z hz => ?_) ?_
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
    rw [inner_add_right, EReal.coe_add]
    exact add_le_add (inner_le_supportFunction hx _) (inner_le_supportFunction hy _)
  apply EReal.add_le_of_forall_lt
  intro a ha b hb
  obtain ⟨x, hx, hax⟩ := lt_biSup_iff.mp ha
  obtain ⟨y, hy, hby⟩ := lt_biSup_iff.mp hb
  refine (add_le_add hax.le hby.le).trans ?_
  rw [← EReal.coe_add, ← inner_add_right]
  exact inner_le_supportFunction (add_mem_add hx hy) _

theorem supportFunction_translate (C : Set H) (a u : H) :
    supportFunction ((fun x => a + x) '' C) u = (⟪u, a⟫ : EReal) + supportFunction C u := by
  rw [← singleton_add, supportFunction_add]
  simp [supportFunction]

theorem supportFunction_image [CompleteSpace H] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] (A : H →L[ℝ] K) (C : Set H) (u : K) :
    supportFunction (A '' C) u = supportFunction C (A.adjoint u) := by
  simp only [supportFunction, iSup_image, A.adjoint_inner_left]

theorem supportFunction_closedConvexHull (C : Set H) :
    supportFunction (closedConvexHull ℝ C) = supportFunction C := by
  funext u
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun b hb => ?_)
    (iSup₂_le fun _ hx => inner_le_supportFunction (subset_closedConvexHull hx) u)
  apply supportFunction_le_coe_iff.mpr
  have h : C ⊆ {x | ⟪x, u⟫ ≤ b} := fun x hx => supportFunction_le_coe_iff.mp hb.le x hx
  exact fun _ hx => closedConvexHull_min h
    (convex_halfSpace_le ⟨fun _ _ => inner_add_left _ _ _, fun _ _ => real_inner_smul_left _ _ _⟩ b)
    (isClosed_le (continuous_id.inner continuous_const) continuous_const) hx

theorem mem_iff_forall_inner_le_supportFunction [CompleteSpace H] (hne : C.Nonempty)
    (hc : Convex ℝ C) (hcl : IsClosed C) {x : H} :
    x ∈ C ↔ ∀ u, (⟪u, x⟫ : EReal) ≤ supportFunction C u := by
  refine ⟨inner_le_supportFunction, fun h => ?_⟩
  obtain ⟨y, hy, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hc x
  have hsup : supportFunction C (x - y) ≤ (⟪x - y, y⟫ : EReal) := by
    refine iSup₂_le fun z hz => EReal.coe_le_coe ?_
    simpa only [inner_sub_right, sub_nonpos] using
      (norm_eq_iInf_iff_real_inner_le_zero hc hy).mp hmin z hz
  have hzero : ⟪x - y, x - y⟫ ≤ 0 := by
    rw [inner_sub_right, sub_nonpos]
    exact EReal.coe_le_coe_iff.mp ((h _).trans hsup)
  rwa [sub_eq_zero.mp (real_inner_self_nonpos.mp hzero)]

theorem convexSubdiff_supportFunction [CompleteSpace H] (hne : C.Nonempty)
    (hc : Convex ℝ C) (hcl : IsClosed C) (u : H) :
    convexSubdiff (supportFunction C) u = {x ∈ C | (⟪u, x⟫ : EReal) = supportFunction C u} := by
  ext x
  constructor
  · rintro ⟨ht, hb, h⟩
    have hu := EReal.coe_toReal ht hb
    have hx : x ∈ C := by
      apply (mem_iff_forall_inner_le_supportFunction hne hc hcl).mpr
      intro v
      have hv := (h (v + u)).trans (supportFunction_add_le C v u)
      rw [add_sub_cancel_right, add_comm (supportFunction C v), ← hu,
        (EReal.addLECancellable_coe _).add_le_add_iff_left, real_inner_comm] at hv
      exact hv
    refine ⟨hx, le_antisymm (inner_le_supportFunction hx _) ?_⟩
    have hz := h 0
    rw [supportFunction_zero hne, zero_sub, inner_neg_right, ← hu, ← EReal.coe_add,
      EReal.coe_nonpos, ← sub_eq_add_neg, sub_nonpos, real_inner_comm] at hz
    rw [← hu]
    exact EReal.coe_le_coe hz
  rintro ⟨hx, heq⟩
  rw [mem_convexSubdiff, ← heq]
  refine ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _, fun v => ?_⟩
  rw [real_inner_comm x, ← EReal.coe_add, inner_sub_right, add_sub_cancel, real_inner_comm]
  exact inner_le_supportFunction hx _

private theorem recessionFunction_eq_of_sublinear [FiniteDimensional ℝ H] {p : H → EReal}
    (hp : IsProperFunction p) (hl : LowerSemicontinuous p)
    (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ x, p (t • x) = (t : EReal) * p x) :
    Convex ℝ (realEpigraph p) ∧ recessionFunction p = p := by
  have ha (q r : H × ℝ) (hq : q ∈ realEpigraph p) (hr : r ∈ realEpigraph p) :
      q + r ∈ realEpigraph p := by
    rw [mem_realEpigraph, Prod.fst_add, Prod.snd_add, EReal.coe_add]
    exact (hadd _ _).trans (add_le_add hq hr)
  have hs (q : H × ℝ) (hq : q ∈ realEpigraph p) {t : ℝ} (ht : 0 ≤ t) :
      t • q ∈ realEpigraph p := by
    have hclosed := (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl).preimage
      (continuous_id.smul (continuous_const (y := q)) : Continuous fun t : ℝ => t • q)
    have hsub : Ioi 0 ⊆ (fun t : ℝ => t • q) ⁻¹' realEpigraph p := by
      intro s hs
      rw [mem_preimage, mem_realEpigraph, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        hsmul s hs, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr (le_of_lt hs))
    exact closure_minimal hsub hclosed (by rwa [closure_Ioi, mem_Ici])
  have hc : Convex ℝ (realEpigraph p) :=
    fun _ hq _ hr _ _ ht hu _ => ha _ _ (hs _ hq ht) (hs _ hr hu)
  obtain ⟨x, hx⟩ := hp.nonempty
  obtain ⟨a, ha'⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
  have hzero : (0 : H × ℝ) ∈ realEpigraph p := by simpa using hs _ ha' (le_refl (0 : ℝ))
  refine ⟨hc, ?_⟩
  funext d
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
    (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
  · exact (mem_recessionCone_realEpigraph_iff hp hc hl (p := (d, r))).mp
      fun q hq _ ht => ha _ _ hq (hs (d, r) hr.le ht)
  have h := (mem_recessionCone_realEpigraph_iff hp hc hl (p := (d, r))).mpr hr.le
  simpa only [one_smul, zero_add, mem_realEpigraph] using h _ hzero 1 zero_le_one

theorem eq_supportFunction_convexSubdiff_zero [FiniteDimensional ℝ H] {p : H → EReal}
    (hp : IsProperFunction p) (hl : LowerSemicontinuous p)
    (hadd : ∀ x y, p (x + y) ≤ p x + p y)
    (hsmul : ∀ (t : ℝ), 0 < t → ∀ x, p (t • x) = (t : EReal) * p x) :
    p = supportFunction (convexSubdiff p 0) := by
  obtain ⟨hc, hr⟩ := recessionFunction_eq_of_sublinear hp hl hadd hsmul
  have hzero : p 0 = 0 := hr ▸ recessionFunction_zero hp hc hl
  have hrepr := hr.symm.trans (recessionFunction_eq_supportFunction hp hc hl)
  refine hrepr.trans (congrArg supportFunction ?_)
  ext u
  simp only [mem_convexSubdiff, hzero, and_iff_right EReal.zero_ne_top,
    and_iff_right EReal.zero_ne_bot, sub_zero, zero_add]
  constructor
  · intro hu y
    rw [real_inner_comm, hrepr]
    exact inner_le_supportFunction hu _
  intro hu
  have h : fenchelConjugate p u ≤ ((0 : ℝ) : EReal) :=
    fenchelConjugate_le_coe_iff.mpr fun y => by simpa using hu y
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h

end Optimlib
