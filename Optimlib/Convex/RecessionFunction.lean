/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.EReal.Inv
public import Optimlib.Convex.ConjugateClosed
public import Optimlib.Convex.Recession

/-!
# Recession functions and bounded sublevels

For a proper closed convex function, the largest unit increment is the support of
its conjugate domain. Its epigraph is the recession cone of the original epigraph.
Horizontal slices then characterize bounded sublevels and give attainment.
-/

@[expose] public section

set_option autoImplicit false

open Bornology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] {f : H → EReal} {x d : H} {r : ℝ}

/-- The supremum of the increments in direction `d` from points in the effective domain. -/
noncomputable def recessionFunction (f : H → EReal) (d : H) : EReal :=
  ⨆ x ∈ effectiveDomain f, f (x + d) - f x

/-- A real upper bound controls every unit step, including steps leaving the domain. -/
theorem recessionFunction_le_coe_iff :
    recessionFunction f d ≤ (r : EReal) ↔ ∀ x ∈ effectiveDomain f, f (x + d) ≤ f x + r := by
  simp only [recessionFunction, iSup₂_le_iff,
    EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top r)) (.inr (EReal.coe_ne_bot r)),
    add_comm (r : EReal)]

variable [InnerProductSpace ℝ H]

/-- Iterate the increment bound along a ray. No affine minorant can grow faster. -/
private theorem support_le_of_recessionFunction_le (hf : IsProperFunction f)
    (h : recessionFunction f d ≤ (r : EReal)) :
    supportFunction (effectiveDomain (fenchelConjugate f)) d ≤ (r : EReal) := by
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨a, ha⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
  have hray (n : ℕ) : f (x + (n : ℝ) • d) ≤ ↑(a + (n : ℝ) * r) := by
    induction n with
    | zero => simpa using (show f x ≤ (a : EReal) from ha)
    | succ n ih =>
      have hstep := recessionFunction_le_coe_iff.mp h _
        (ne_top_of_le_ne_top (EReal.coe_ne_top _) ih)
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, add_mul, one_mul, ← add_assoc,
        EReal.coe_add]
      exact hstep.trans (add_le_add_left ih _)
  simp only [supportFunction, iSup₂_le_iff, EReal.coe_le_coe_iff]
  intro u hu
  obtain ⟨b, hb⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hu
  by_contra! hlt
  obtain ⟨n, hn⟩ := exists_nat_gt ((a + b - ⟪x, u⟫) / (⟪d, u⟫ - r))
  have hbound := EReal.coe_le_coe_iff.mp ((fenchelConjugate_le_coe_iff.mp hb _).trans (hray n))
  rw [real_inner_comm, inner_add_left, real_inner_smul_left] at hbound
  linarith only [hbound, (div_lt_iff₀ (sub_pos.mpr hlt)).mp hn]

private theorem convex_real_sublevel (hc : Convex ℝ (realEpigraph f)) (r : ℝ) :
    Convex ℝ {x | f x ≤ (r : EReal)} := by
  intro x hx y hy a b ha hb hab
  have h := hc (x := (x, r)) (y := (y, r)) hx hy ha hb hab
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul,
    ← add_mul, hab, one_mul] at h
  exact h

variable [FiniteDimensional ℝ H]

/-- Conversely the slope bound preserves every half-space of the biconjugate epigraph. -/
private theorem mem_recessionCone_of_support_le (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (h : supportFunction (effectiveDomain (fenchelConjugate f)) d ≤ (r : EReal)) :
    (d, r) ∈ recessionCone (realEpigraph f) := by
  simp only [supportFunction, iSup₂_le_iff, EReal.coe_le_coe_iff] at h
  rintro ⟨x, a⟩ hx t ht
  change f x ≤ (a : EReal) at hx
  change f (x + t • d) ≤ ↑(a + t * r)
  rw [← fenchelMoreau hf hc hl, fenchelConjugate_le_coe_iff] at hx ⊢
  intro u
  by_cases hu : fenchelConjugate f u = ⊤
  · rw [hu]; exact le_top
  refine (EReal.coe_le_coe ?_).trans (hx u)
  rw [inner_add_left, real_inner_smul_left]
  linarith only [mul_le_mul_of_nonneg_left (h u hu) ht]

/-- A direction and height preserve the epigraph iff the height bounds the recession value. -/
theorem mem_recessionCone_realEpigraph_iff (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) {p : H × ℝ} :
    p ∈ recessionCone (realEpigraph f) ↔ recessionFunction f p.1 ≤ (p.2 : EReal) := by
  rcases p with ⟨d, r⟩
  refine ⟨fun h => recessionFunction_le_coe_iff.mpr ?_, fun h =>
    mem_recessionCone_of_support_le hf hc hl (support_le_of_recessionFunction_le hf h)⟩
  intro x hx
  have hp : (x, (f x).toReal) ∈ realEpigraph f := (hf.coe_toReal hx).ge
  simpa only [one_smul, Prod.mk_add_mk, mem_realEpigraph, EReal.coe_add, hf.coe_toReal hx]
    using h _ hp 1 zero_le_one

/-- The epigraph of the recession function consists of all epigraph recession directions. -/
theorem realEpigraph_recessionFunction (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    realEpigraph (recessionFunction f) = recessionCone (realEpigraph f) := by
  ext p
  exact (mem_recessionCone_realEpigraph_iff hf hc hl).symm

/-- The recession function is the support function of the conjugate's effective domain. -/
theorem recessionFunction_eq_supportFunction (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    recessionFunction f = supportFunction (effectiveDomain (fenchelConjugate f)) := by
  funext d
  refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
    (EReal.le_of_forall_lt_iff_le.mp fun _ hr => support_le_of_recessionFunction_le hf hr.le)
  exact (mem_recessionCone_realEpigraph_iff hf hc hl (p := (d, r))).mp
    (mem_recessionCone_of_support_le hf hc hl hr.le)

/-- The zero direction has zero recession value. -/
theorem recessionFunction_zero (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    recessionFunction f 0 = 0 := by
  rw [recessionFunction_eq_supportFunction hf hc hl]
  obtain ⟨u, hu⟩ := (hf.fenchelConjugate hc hl).nonempty
  refine le_antisymm (iSup₂_le fun v _ => by simp) ?_
  have h : (⟪(0 : H), u⟫ : EReal) ≤ supportFunction (effectiveDomain (fenchelConjugate f)) 0 :=
    le_iSup₂ (f := fun v _ => (⟪(0 : H), v⟫ : EReal)) u hu
  simpa using h

/-- Infinite upward growth is possible, but the recession value is never `⊥`. -/
theorem recessionFunction_ne_bot (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) (d : H) :
    recessionFunction f d ≠ ⊥ := by
  rw [recessionFunction_eq_supportFunction hf hc hl]
  obtain ⟨u, hu⟩ := (hf.fenchelConjugate hc hl).nonempty
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot ⟪d, u⟫)
    (le_iSup₂ (f := fun v _ => (⟪d, v⟫ : EReal)) u hu)

/-- At any finite base point, take the supremum of all positive-step difference quotients.
The quotient stays in `EReal` so that steps leaving the domain contribute `⊤`. -/
theorem recessionFunction_eq_iSup_div (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hx : x ∈ effectiveDomain f) (d : H) :
    recessionFunction f d = ⨆ t : ℝ, ⨆ _ : 0 < t, (f (x + t • d) - f x) / (t : EReal) := by
  have hp : (x, (f x).toReal) ∈ realEpigraph f := (hf.coe_toReal hx).ge
  have hiff (r : ℝ) : recessionFunction f d ≤ (r : EReal) ↔
      (⨆ t : ℝ, ⨆ _ : 0 < t, (f (x + t • d) - f x) / (t : EReal)) ≤ (r : EReal) := by
    refine (mem_recessionCone_realEpigraph_iff hf hc hl (p := (d, r))).symm.trans ?_
    rw [mem_recessionCone_iff_of_mem (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl) hc hp,
      iSup₂_le_iff]
    have hstep (t : ℝ) (ht : 0 < t) :
        (f (x + t • d) - f x) / (t : EReal) ≤ (r : EReal) ↔
          (x, (f x).toReal) + t • (d, r) ∈ realEpigraph f := by
      rw [EReal.div_le_iff_le_mul (EReal.coe_pos.mpr ht) (EReal.coe_ne_top t),
        EReal.sub_le_iff_le_add (.inl (hf.ne_bot x)) (.inl hx), add_comm _ (f x)]
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_realEpigraph, EReal.coe_add,
        EReal.coe_mul, hf.coe_toReal hx]
    refine ⟨fun h t ht => (hstep t ht).mpr (h t ht.le), fun h t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · simpa using hp
    exact (hstep t ht).mp (h t ht)
  exact le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun r hr => (hiff r).mpr hr.le)
    (EReal.le_of_forall_lt_iff_le.mp fun r hr => (hiff r).mp hr.le)

/-- Every nonempty real sublevel has the same recession directions: those with
nonpositive recession value. -/
theorem recessionCone_sublevel (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hne : {x | f x ≤ (r : EReal)}.Nonempty) :
    recessionCone {x | f x ≤ (r : EReal)} = {d | recessionFunction f d ≤ 0} := by
  obtain ⟨x, hx⟩ := hne
  have hp : (x, r) ∈ realEpigraph f := hx
  have hs : IsClosed {x | f x ≤ (r : EReal)} := lowerSemicontinuous_iff_isClosed_preimage.mp hl r
  ext d
  change d ∈ recessionCone {x | f x ≤ (r : EReal)} ↔ recessionFunction f d ≤ 0
  rw [← EReal.coe_zero]
  refine Iff.trans ?_ (mem_recessionCone_realEpigraph_iff hf hc hl (p := (d, 0)))
  rw [mem_recessionCone_iff_of_mem hs (convex_real_sublevel hc r) hx,
    mem_recessionCone_iff_of_mem (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl) hc hp]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, mem_realEpigraph, Set.mem_ofPred_eq]

/-- A nonempty sublevel is bounded exactly when every nonzero direction has positive growth. -/
theorem isBounded_sublevel_iff_recessionFunction_pos (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (hne : {x | f x ≤ (r : EReal)}.Nonempty) :
    IsBounded {x | f x ≤ (r : EReal)} ↔ ∀ d ≠ 0, 0 < recessionFunction f d := by
  rw [isBounded_iff_recessionCone_eq_singleton hne
    (lowerSemicontinuous_iff_isClosed_preimage.mp hl r) (convex_real_sublevel hc r),
    recessionCone_sublevel hf hc hl hne, Set.eq_singleton_iff_unique_mem]
  refine ⟨fun h d hd => lt_of_not_ge fun hle => hd (h.2 d hle),
    fun h => ⟨(recessionFunction_zero hf hc hl).le, fun d hd => ?_⟩⟩
  by_contra hne
  exact (h d hne).not_ge hd

/-- The boundedness criterion also covers all levels at once, including empty levels. -/
theorem forall_isBounded_sublevel_iff_recessionFunction_pos (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    (∀ r : ℝ, IsBounded {x | f x ≤ (r : EReal)}) ↔ ∀ d ≠ 0, 0 < recessionFunction f d := by
  constructor
  · obtain ⟨x, hx⟩ := hf.nonempty
    obtain ⟨r, hr⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
    exact fun h => (isBounded_sublevel_iff_recessionFunction_pos hf hc hl (r := r) ⟨x, hr⟩).mp (h r)
  intro h r
  by_cases hne : {x | f x ≤ (r : EReal)}.Nonempty
  · exact (isBounded_sublevel_iff_recessionFunction_pos hf hc hl hne).mpr h
  rw [Set.not_nonempty_iff_eq_empty.mp hne]
  exact isBounded_empty

/-- It suffices to find just one level that is both nonempty and bounded. -/
theorem exists_isBounded_sublevel_iff_recessionFunction_pos (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    (∃ r : ℝ, {x | f x ≤ (r : EReal)}.Nonempty ∧ IsBounded {x | f x ≤ (r : EReal)}) ↔
      ∀ d ≠ 0, 0 < recessionFunction f d := by
  constructor
  · rintro ⟨r, hne, hb⟩
    exact (isBounded_sublevel_iff_recessionFunction_pos hf hc hl hne).mp hb
  intro h
  obtain ⟨x, hx⟩ := hf.nonempty
  obtain ⟨r, hr⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hx
  exact ⟨r, ⟨x, hr⟩, (forall_isBounded_sublevel_iff_recessionFunction_pos hf hc hl).mpr h r⟩

/-- Positive growth in every nonzero direction gives a finite global minimum. -/
theorem exists_isMinOn_of_recessionFunction_pos (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    (h : ∀ d ≠ 0, 0 < recessionFunction f d) :
    ∃ x ∈ effectiveDomain f, IsMinOn f Set.univ x := by
  obtain ⟨r, hne, hb⟩ := (exists_isBounded_sublevel_iff_recessionFunction_pos hf hc hl).mpr h
  have hs := Metric.isCompact_of_isClosed_isBounded
    (lowerSemicontinuous_iff_isClosed_preimage.mp hl r) hb
  obtain ⟨x, hx, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn hne hs (hl.lowerSemicontinuousOn _)
  refine ⟨x, ne_top_of_le_ne_top (EReal.coe_ne_top r) hx, isMinOn_univ_iff.mpr fun y => ?_⟩
  rcases le_total (f y) (r : EReal) with hy | hy
  · exact hmin hy
  · exact le_trans hx hy

end Optimlib
