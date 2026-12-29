module

public import Optimlib.Convex.Biconjugate
public import Optimlib.Convex.ConjugateSum
import Mathlib.Analysis.InnerProductSpace.Continuous

@[expose] public section

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f g : H → EReal} {x u : H} {ε δ : ℝ}

def epsilonSubdiff (f : H → EReal) (x : H) (ε : ℝ) : Set H :=
  {u | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ y, f x + (⟪u, y - x⟫ : EReal) ≤ f y + ε}

theorem mem_epsilonSubdiff : u ∈ epsilonSubdiff f x ε ↔
    f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ y, f x + (⟪u, y - x⟫ : EReal) ≤ f y + ε := Iff.rfl

theorem mem_epsilonSubdiff_coe_iff {g : H → ℝ} :
    u ∈ epsilonSubdiff (fun y => (g y : EReal)) x ε ↔ ∀ y, g x + ⟪u, y - x⟫ ≤ g y + ε := by
  simp only [mem_epsilonSubdiff, EReal.coe_ne_top, EReal.coe_ne_bot, ne_eq,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

@[simp] theorem epsilonSubdiff_zero (f : H → EReal) (x : H) :
    epsilonSubdiff f x 0 = convexSubdiff f x := by
  simp [epsilonSubdiff, convexSubdiff]

theorem epsilonSubdiff_eq_empty_of_neg (hε : ε < 0) : epsilonSubdiff f x ε = ∅ := by
  apply eq_empty_of_forall_notMem
  intro u hu
  have h := hu.2.2 x
  rw [sub_self, inner_zero_right, EReal.coe_zero, add_zero, ← EReal.coe_toReal hu.1 hu.2.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  exact (add_lt_of_neg_right (f x).toReal hε).not_ge h

theorem epsilonSubdiff_mono (h : ε ≤ δ) : epsilonSubdiff f x ε ⊆ epsilonSubdiff f x δ :=
  fun _ hu => ⟨hu.1, hu.2.1, fun y => (hu.2.2 y).trans (add_le_add le_rfl (EReal.coe_le_coe h))⟩

theorem iInter_epsilonSubdiff_pos (f : H → EReal) (x : H) :
    (⋂ ε : ℝ, ⋂ _ : 0 < ε, epsilonSubdiff f x ε) = convexSubdiff f x := by
  refine Subset.antisymm (fun u hu => ?_) (subset_iInter fun ε => subset_iInter fun hε => ?_)
  · have h := mem_iInter₂.mp hu 1 zero_lt_one
    refine ⟨h.1, h.2.1, fun y => EReal.sub_nonpos.mp ?_⟩
    rw [← EReal.le_of_forall_lt_iff_le]
    exact fun ε hε => EReal.sub_le_of_le_add' ((mem_iInter₂.mp hu ε (by exact_mod_cast hε)).2.2 y)
  · simpa only [epsilonSubdiff_zero] using epsilonSubdiff_mono (f := f) (x := x) hε.le

private theorem epsilonSubdiff_eq_iInter (ht : f x ≠ ⊤) (hb : f x ≠ ⊥) :
    epsilonSubdiff f x ε = ⋂ y, ⋂ r : ℝ, ⋂ (_ : f y + ε < (r : EReal)),
      {u | ⟪u, y - x⟫ ≤ r - (f x).toReal} := by
  ext u
  simp only [mem_epsilonSubdiff, ht, hb, ne_eq, not_false_eq_true, true_and,
    mem_iInter, mem_ofPred_eq, le_sub_iff_add_le', ← EReal.coe_le_coe_iff, EReal.coe_add,
    EReal.coe_toReal ht hb, EReal.le_of_forall_lt_iff_le]

theorem convex_epsilonSubdiff (f : H → EReal) (x : H) (ε : ℝ) :
    Convex ℝ (epsilonSubdiff f x ε) := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥
  · rw [epsilonSubdiff_eq_iInter h.1 h.2]
    exact convex_iInter fun _ => convex_iInter fun _ => convex_iInter fun _ =>
      convex_halfSpace_le ⟨fun _ _ => inner_add_left _ _ _, fun _ _ => real_inner_smul_left _ _ _⟩ _
  · rw [show epsilonSubdiff f x ε = ∅ from eq_empty_of_forall_notMem fun _ hu => h ⟨hu.1, hu.2.1⟩]
    exact convex_empty

theorem isClosed_epsilonSubdiff (f : H → EReal) (x : H) (ε : ℝ) :
    IsClosed (epsilonSubdiff f x ε) := by
  by_cases h : f x ≠ ⊤ ∧ f x ≠ ⊥
  · rw [epsilonSubdiff_eq_iInter h.1 h.2]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_id.inner continuous_const) continuous_const
  · rw [show epsilonSubdiff f x ε = ∅ from eq_empty_of_forall_notMem fun _ hu => h ⟨hu.1, hu.2.1⟩]
    exact isClosed_empty

theorem mem_epsilonSubdiff_iff_fenchelYoung (hf : IsProperFunction f) :
    u ∈ epsilonSubdiff f x ε ↔ f x + fenchelConjugate f u ≤ (↑(⟪u, x⟫ + ε) : EReal) := by
  by_cases hx : f x = ⊤
  · simp [mem_epsilonSubdiff, hx, EReal.top_add_of_ne_bot (hf.fenchelConjugate_ne_bot u)]
  rw [mem_epsilonSubdiff, and_iff_right hx, and_iff_right (hf.ne_bot x), ← hf.coe_toReal hx,
    add_comm _ (fenchelConjugate f u),
    ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
    ← EReal.coe_sub, fenchelConjugate_le_coe_iff]
  refine forall_congr' fun y => ?_
  rw [← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε)),
    ← EReal.coe_add, ← EReal.coe_sub, inner_sub_right]
  ring_nf

theorem zero_mem_epsilonSubdiff_iff (hf : IsProperFunction f) :
    0 ∈ epsilonSubdiff f x ε ↔ ∀ y, f x ≤ f y + ε := by
  simp only [mem_epsilonSubdiff, inner_zero_left, EReal.coe_zero, add_zero]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, hf.ne_bot x, h⟩⟩
  obtain ⟨y, hy⟩ := hf.nonempty
  exact ne_top_of_le_ne_top (EReal.add_ne_top hy (EReal.coe_ne_top ε)) (h y)

theorem add_epsilonSubdiff_subset (f g : H → EReal) (x : H) (ε δ : ℝ) :
    epsilonSubdiff f x ε + epsilonSubdiff g x δ ⊆ epsilonSubdiff (f + g) x (ε + δ) := by
  rintro _ ⟨v, hv, w, hw, rfl⟩
  refine ⟨EReal.add_ne_top hv.1 hw.1, EReal.add_ne_bot_iff.mpr ⟨hv.2.1, hw.2.1⟩, fun y => ?_⟩
  simp only [Pi.add_apply, inner_add_left, EReal.coe_add]
  rw [add_add_add_comm, add_add_add_comm (f y)]
  exact add_le_add (hv.2.2 y) (hw.2.2 y)

variable [FiniteDimensional ℝ H]

theorem epsilonSubdiff_nonempty (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) (hx : x ∈ effectiveDomain f) (hε : 0 < ε) :
    (epsilonSubdiff f x ε).Nonempty := by
  have h : (↑((f x).toReal - ε) : EReal) < fenchelConjugate (fenchelConjugate f) x := by
    rw [fenchelMoreau hf hc hl]
    exact (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ hε)).trans_eq (hf.coe_toReal hx)
  obtain ⟨u, hu⟩ := lt_iSup_iff.mp h
  refine ⟨u, (mem_epsilonSubdiff_iff_fenchelYoung hf).mpr ?_⟩
  have h' := (EReal.add_lt_of_lt_sub hu).le
  rw [real_inner_comm, EReal.coe_sub] at h'
  rw [← hf.coe_toReal hx, EReal.coe_add, add_comm _ (fenchelConjugate f u),
    ← EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot ε)) (.inl (EReal.coe_ne_top ε)),
    sub_eq_add_neg, add_assoc, ← sub_eq_add_neg, add_comm]
  exact h'

theorem epsilonSubdiff_add_of_ri (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      a ∈ intrinsicInterior ℝ (effectiveDomain g)) (x : H) (ε : ℝ) :
    epsilonSubdiff (f + g) x ε =
      ⋃ δ ∈ Icc 0 ε, epsilonSubdiff f x δ + epsilonSubdiff g x (ε - δ) := by
  refine Subset.antisymm (fun u hu => ?_) (iUnion₂_subset fun δ _ => ?_)
  · have hp : IsProperFunction (f + g) :=
      ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, hg.ne_bot y⟩, x, hu.1⟩
    have h := (mem_epsilonSubdiff_iff_fenchelYoung hp).mp hu
    have ht := ((EReal.add_ne_top_iff_ne_top₂ (hp.ne_bot x) (hp.fenchelConjugate_ne_bot u)).mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) h)).2
    obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_eq_of_ri hf hg hcf hcg hcq ht
    rw [hv, Pi.add_apply, add_add_add_comm] at h
    let a := f x + fenchelConjugate f (u - v)
    let b := g x + fenchelConjugate g v
    have ha : (⟪u - v, x⟫ : EReal) ≤ a := fenchelYoung hf x _
    have hb : (⟪v, x⟫ : EReal) ≤ b := fenchelYoung hg x _
    have ha' := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) ha
    have hb' := ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hb
    obtain ⟨hat, hbt⟩ := (EReal.add_ne_top_iff_ne_top₂ ha' hb').mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) h)
    change a + b ≤ _ at h
    rw [← EReal.coe_toReal hat ha', ← EReal.coe_toReal hbt hb', ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h
    rw [← EReal.coe_toReal hat ha', EReal.coe_le_coe_iff, inner_sub_left] at ha
    rw [← EReal.coe_toReal hbt hb', EReal.coe_le_coe_iff] at hb
    let δ := a.toReal - ⟪u - v, x⟫
    refine mem_iUnion₂.mpr ⟨δ, ⟨?_, ?_⟩, u - v, (mem_epsilonSubdiff_iff_fenchelYoung hf).mpr ?_,
      v, (mem_epsilonSubdiff_iff_fenchelYoung hg).mpr ?_, sub_add_cancel _ _⟩
    · unfold δ; rw [inner_sub_left]; linarith
    · unfold δ; rw [inner_sub_left]; linarith
    · rw [show ⟪u - v, x⟫ + δ = a.toReal from add_sub_cancel _ _, EReal.coe_toReal hat ha']
    · refine (EReal.coe_toReal hbt hb').ge.trans (EReal.coe_le_coe ?_)
      unfold δ; rw [inner_sub_left]; linarith
  · simpa only [add_sub_cancel] using add_epsilonSubdiff_subset f g x δ (ε - δ)

end Optimlib
