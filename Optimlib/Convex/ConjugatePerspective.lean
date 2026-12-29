module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Convex.Perspective
public import Optimlib.Convex.RecessionFunction

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → EReal} {q : WithLp 2 (H × ℝ)}

noncomputable def extendedPerspective (f : H → EReal) (p : WithLp 2 (H × ℝ)) : EReal :=
  if 0 < p.snd then (p.snd : EReal) * f (p.snd⁻¹ • p.fst) else ⊤

noncomputable def closedPerspective (f : H → EReal) (p : WithLp 2 (H × ℝ)) : EReal :=
  if p.snd = 0 then recessionFunction f p.fst else extendedPerspective f p

theorem extendedPerspective_coe (g : H → ℝ) (p : WithLp 2 (H × ℝ)) (ht : 0 < p.snd) :
    extendedPerspective (fun x => (g x : EReal)) p = (perspective g p.ofLp : EReal) := by
  rw [extendedPerspective, ite_eq_left ht, perspective, EReal.coe_mul]
  rfl

theorem IsProperFunction.extendedPerspective (hf : IsProperFunction f) :
    IsProperFunction (extendedPerspective f) := by
  refine ⟨fun p => ?_, ?_⟩
  · unfold Optimlib.extendedPerspective
    split
    · rename_i ht
      exact (EReal.mul_ne_bot _ _).mpr ⟨.inl (EReal.coe_ne_bot _), .inr (hf.ne_bot _),
        .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.mpr ht.le)⟩
    · exact top_ne_bot
  · obtain ⟨x, hx⟩ := hf.nonempty
    exact ⟨WithLp.toLp 2 (x, (1 : ℝ)), by simpa [Optimlib.extendedPerspective,
      mem_effectiveDomain] using mem_effectiveDomain.mp hx⟩

private theorem perspective_bound_iff (hf : IsProperFunction f) {r : ℝ} :
    fenchelConjugate (extendedPerspective f) q ≤ (r : EReal) ↔
      ∀ x ∈ effectiveDomain f, ∀ t : ℝ, 0 < t → t * (⟪q.fst, x⟫ + q.snd - (f x).toReal) ≤ r := by
  have hray (x : H) (hx : x ∈ effectiveDomain f) (t : ℝ) (ht : 0 < t) :
      (↑(⟪q, WithLp.toLp 2 (t • x, t)⟫ - r) : EReal) ≤
        extendedPerspective f (WithLp.toLp 2 (t • x, t)) ↔
        t * (⟪q.fst, x⟫ + q.snd - (f x).toReal) ≤ r := by
    rw [WithLp.prod_inner_apply, Real.inner_apply]
    change (↑(⟪q.fst, t • x⟫ + q.snd * t - r) : EReal) ≤
      (if 0 < t then (t : EReal) * f (t⁻¹ • t • x) else ⊤) ↔ _
    rw [ite_eq_left ht, inv_smul_smul₀ ht.ne', ← hf.coe_toReal hx, ← EReal.coe_mul,
      EReal.coe_le_coe_iff, EReal.toReal_coe, real_inner_smul_right]
    constructor <;> intro h <;> linarith
  rw [fenchelConjugate_le_coe_iff]
  refine ⟨fun h x hx t ht => (hray x hx t ht).mp (h _), fun h p => ?_⟩
  by_cases ht : 0 < p.snd
  · by_cases hx : f (p.snd⁻¹ • p.fst) = ⊤
    · rw [extendedPerspective, ite_eq_left ht, hx, EReal.coe_mul_top_of_pos ht]; exact le_top
    have hp := (hray _ hx _ ht).mpr (h _ hx _ ht)
    rw [smul_inv_smul₀ ht.ne'] at hp
    exact hp
  · rw [extendedPerspective, ite_eq_right ht]; exact le_top

private theorem perspective_dual_iff {s : ℝ} {u : H} :
    fenchelConjugate f u + (s : EReal) ≤ 0 ↔ fenchelConjugate f u ≤ ↑(-s) := by
  rw [← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    sub_eq_add_neg, zero_add, EReal.coe_neg]

theorem fenchelConjugate_extendedPerspective (hf : IsProperFunction f) :
    fenchelConjugate (extendedPerspective f) = convexIndicator
      {q : WithLp 2 (H × ℝ) | fenchelConjugate f q.fst + (q.snd : EReal) ≤ 0} := by
  funext q
  refine le_antisymm ?_ (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
  · by_cases hq : fenchelConjugate f q.fst + (q.snd : EReal) ≤ 0
    · rw [convexIndicator_of_mem hq, ← EReal.coe_zero, perspective_bound_iff hf]
      intro x hx t ht
      have h := fenchelConjugate_le_coe_iff.mp (perspective_dual_iff.mp hq) x
      rw [← hf.coe_toReal hx, EReal.coe_le_coe_iff, sub_neg_eq_add] at h
      exact mul_nonpos_of_nonneg_of_nonpos ht.le (sub_nonpos.mpr h)
    · rw [convexIndicator_of_notMem hq]; exact le_top
  · have hb := (perspective_bound_iff hf).mp hr.le
    have hq : fenchelConjugate f q.fst + (q.snd : EReal) ≤ 0 := by
      rw [perspective_dual_iff, fenchelConjugate_le_coe_iff]
      intro x
      by_cases hx : f x = ⊤
      · rw [hx]; exact le_top
      rw [← hf.coe_toReal hx, EReal.coe_le_coe_iff, sub_neg_eq_add]
      by_contra! h
      obtain ⟨t, ht⟩ := exists_gt (max 0 (r / (⟪q.fst, x⟫ + q.snd - (f x).toReal)))
      exact (not_lt.mpr (hb x hx t (lt_of_le_of_lt (le_max_left _ _) ht)))
        ((div_lt_iff₀ (sub_pos.mpr h)).mp (lt_of_le_of_lt (le_max_right _ _) ht))
    rw [convexIndicator_of_mem hq, EReal.coe_nonneg]
    obtain ⟨x, hx⟩ := hf.nonempty
    have hlim : Filter.Tendsto (fun t : ℝ => t * (⟪q.fst, x⟫ + q.snd - (f x).toReal))
        (𝓝[>] 0) (𝓝 0) := by
      simpa [Pi.mul_def] using ((continuous_id.mul (continuous_const (y := ⟪q.fst, x⟫ + q.snd -
        (f x).toReal))).continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    exact le_of_tendsto hlim (Filter.mem_of_superset self_mem_nhdsWithin (hb x hx))

variable [FiniteDimensional ℝ H]

theorem fenchelConjugate_fenchelConjugate_extendedPerspective (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    fenchelConjugate (fenchelConjugate (extendedPerspective f)) = closedPerspective f := by
  funext p
  rw [closedPerspective]
  by_cases ht : p.snd = 0
  · rw [ite_eq_left ht, recessionFunction_eq_supportFunction hf hc hl,
      fenchelConjugate_extendedPerspective hf, fenchelConjugate_convexIndicator]
    simp only [supportFunction]
    refine le_antisymm (iSup₂_le fun q hq => ?_) (iSup₂_le fun u hu => ?_)
    · have hu := ne_top_of_le_ne_top (EReal.coe_ne_top _) (perspective_dual_iff.mp hq)
      rw [WithLp.prod_inner_apply, Real.inner_apply]
      change (↑(⟪p.fst, q.fst⟫ + p.snd * q.snd) : EReal) ≤ _
      rw [ht, zero_mul, add_zero]
      exact le_iSup₂ (f := fun v _ => (⟪p.fst, v⟫ : EReal)) q.fst hu
    · let q := WithLp.toLp 2 (u, -(fenchelConjugate f u).toReal)
      have hq : fenchelConjugate f q.fst + (q.snd : EReal) ≤ 0 := by
        rw [perspective_dual_iff]
        change fenchelConjugate f u ≤ ↑(- -(fenchelConjugate f u).toReal)
        rw [neg_neg]; exact EReal.le_coe_toReal hu
      refine le_iSup₂_of_le q hq ?_
      rw [WithLp.prod_inner_apply, Real.inner_apply]
      change (⟪p.fst, u⟫ : EReal) ≤ ↑(⟪p.fst, u⟫ + p.snd * q.snd)
      rw [ht, zero_mul, add_zero]
  rw [ite_eq_right ht]
  refine le_antisymm (fenchelConjugate_fenchelConjugate_le hf.extendedPerspective p) ?_
  rw [fenchelConjugate_extendedPerspective hf, fenchelConjugate_convexIndicator]
  apply EReal.le_of_forall_lt_iff_le.mp
  intro r hr
  have hb (u : H) (s : ℝ) (hs : fenchelConjugate f u ≤ ↑(-s)) :
      ⟪p.fst, u⟫ + p.snd * s ≤ r := by
    have h := (iSup₂_le_iff.mp hr.le) (WithLp.toLp 2 (u, s)) (perspective_dual_iff.mpr hs)
    rw [EReal.coe_le_coe_iff, WithLp.prod_inner_apply, Real.inner_apply] at h
    exact h
  have hpos : 0 < p.snd := by
    refine lt_of_le_of_ne (le_of_not_gt fun hneg => ?_) (Ne.symm ht)
    obtain ⟨u, hu⟩ := (hf.fenchelConjugate hc hl).nonempty
    obtain ⟨s, hs⟩ := exists_lt (min (-(fenchelConjugate f u).toReal) ((r - ⟪p.fst, u⟫) / p.snd))
    obtain ⟨hs₁, hs₂⟩ := lt_min_iff.mp hs
    have h := hb u s ((EReal.le_coe_toReal hu).trans (EReal.coe_le_coe (by linarith only [hs₁])))
    linarith only [h, (lt_div_iff_of_neg hneg).mp hs₂]
  rw [extendedPerspective, ite_eq_left hpos, mul_comm,
    ← EReal.le_div_iff_mul_le (EReal.coe_pos.mpr hpos) (EReal.coe_ne_top _), ← EReal.coe_div,
    ← fenchelMoreau hf hc hl, fenchelConjugate_le_coe_iff]
  intro u
  by_cases hu : fenchelConjugate f u = ⊤
  · rw [hu]; exact le_top
  have h := hb u (-(fenchelConjugate f u).toReal) (by rw [neg_neg]; exact EReal.le_coe_toReal hu)
  rw [← (hf.fenchelConjugate hc hl).coe_toReal hu, EReal.coe_le_coe_iff, real_inner_smul_left,
    ← div_eq_inv_mul, ← sub_div, div_le_iff₀ hpos]
  linarith

end Optimlib
