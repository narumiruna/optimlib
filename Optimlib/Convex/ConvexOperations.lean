module

public import Mathlib.Analysis.Convex.Function
public import Optimlib.Convex.Conjugate
import Mathlib.Data.EReal.Inv

@[expose] public section

set_option autoImplicit false

open Set

namespace Optimlib

variable {X Y ι : Type*} {c : ℝ} {s : Finset ι} {w : ι → ℝ} {F : ι → X → EReal}

theorem effectiveDomain_const_mul (hc : 0 < c) (f : X → EReal) :
    effectiveDomain (fun x => (c : EReal) * f x) = effectiveDomain f := by
  ext x
  simp [mem_effectiveDomain, EReal.mul_ne_top, hc.le, hc.not_ge]

private theorem weightedSum_ne_bot (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 < w i → ∀ x, F i x ≠ ⊥) (x : X) :
    ∑ i ∈ s, (w i : EReal) * F i x ≠ ⊥ := by
  refine Finset.sum_induction _ (· ≠ ⊥) (fun _ _ ha hb => EReal.add_ne_bot_iff.mpr ⟨ha, hb⟩)
    EReal.zero_ne_bot fun i hi => ?_
  rcases (hw i hi).eq_or_lt with h | h
  · simp [← h]
  · simp [EReal.mul_ne_bot, h.le, hf i hi h x]

theorem effectiveDomain_weightedSum (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 < w i → ∀ x, F i x ≠ ⊥) :
    effectiveDomain (fun x => ∑ i ∈ s, (w i : EReal) * F i x) =
      {x | ∀ i ∈ s, 0 < w i → x ∈ effectiveDomain (F i)} := by
  classical
  ext x
  simp only [mem_effectiveDomain, mem_ofPred_eq]
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hw hf ⊢
    have hne := weightedSum_ne_bot hw.2 hf.2 x
    rw [Finset.sum_insert hi]
    rcases hw.1.eq_or_lt with h | h
    · simp [← h, ih hw.2 hf.2]
    · have hmul : (w i : EReal) * F i x ≠ ⊥ := by simp [EReal.mul_ne_bot, h.le, hf.1 h x]
      rw [EReal.add_ne_top_iff_ne_top₂ hmul hne, ih hw.2 hf.2, and_congr_left_iff]
      intro _
      simpa only [mem_effectiveDomain, h, true_implies] using
        (Set.ext_iff.mp (effectiveDomain_const_mul h (F i)) x)

variable [AddCommGroup X] [Module ℝ X] {f g : X → EReal}

theorem convex_realEpigraph_comp_affineMap [AddCommGroup Y] [Module ℝ Y]
    (A : X →ᵃ[ℝ] Y) {φ : Y → EReal} (hc : Convex ℝ (realEpigraph φ)) :
    Convex ℝ (realEpigraph (φ ∘ A)) := by
  rintro ⟨x, r⟩ hx ⟨y, t⟩ hy a b ha hb hab
  change φ (A (a • x + b • y)) ≤ (↑(a * r + b * t) : EReal)
  rw [Convex.combo_affine_apply hab]
  exact hc (x := (A x, r)) hx (y := (A y, t)) hy ha hb hab

theorem convex_realEpigraph_comp_monotone {φ : EReal → EReal} (hf : ∀ x, f x ≠ ⊥)
    (hc : Convex ℝ (realEpigraph f)) (hm : Monotone φ) (ht : φ ⊤ = ⊤)
    (hφ : Convex ℝ (realEpigraph (fun t : ℝ => φ t))) :
    Convex ℝ (realEpigraph (φ ∘ f)) := by
  have fin {x : X} {r : ℝ} (h : φ (f x) ≤ (r : EReal)) : f x ≠ ⊤ := by
    intro hx
    rw [hx, ht] at h
    exact EReal.coe_ne_top r (top_unique h)
  rintro ⟨x, r⟩ hx ⟨y, t⟩ hy a b ha hb hab
  have hx' := fin (x := x) (r := r) hx
  have hy' := fin (x := y) (r := t) hy
  have h := hc (x := (x, (f x).toReal)) (EReal.le_coe_toReal hx')
    (y := (y, (f y).toReal)) (EReal.le_coe_toReal hy') ha hb hab
  refine (hm (mem_realEpigraph.mp h)).trans (hφ (x := ((f x).toReal, r)) ?_
    (y := ((f y).toReal, t)) ?_ ha hb hab)
  · change φ (↑(f x).toReal) ≤ (r : EReal)
    rwa [EReal.coe_toReal hx' (hf x)]
  · change φ (↑(f y).toReal) ≤ (t : EReal)
    rwa [EReal.coe_toReal hy' (hf y)]

private theorem convex_epi_zero : Convex ℝ (realEpigraph (fun _ : X => 0)) := by
  simpa [realEpigraph] using (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := X))).convex_epigraph

theorem convex_realEpigraph_const_mul (hc : 0 ≤ c) (hf : Convex ℝ (realEpigraph f)) :
    Convex ℝ (realEpigraph (fun x => (c : EReal) * f x)) := by
  rcases hc.eq_or_lt with rfl | hc
  · simpa using (convex_epi_zero (X := X))
  have scale {x : X} {r : ℝ} (h : (c : EReal) * f x ≤ (r : EReal)) :
      (x, c⁻¹ * r) ∈ realEpigraph f := by
    have h' := mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)
    rwa [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul,
      ← EReal.coe_mul] at h'
  rintro ⟨x, r⟩ hx ⟨y, t⟩ hy a b ha hb hab
  have h := hf (scale (x := x) (r := r) hx) (scale (x := y) (r := t) hy) ha hb hab
  change f (a • x + b • y) ≤ (↑(a * (c⁻¹ * r) + b * (c⁻¹ * t)) : EReal) at h
  refine (mul_le_mul_of_nonneg_left h (EReal.coe_nonneg.mpr hc.le)).trans ?_
  rw [← EReal.coe_mul]
  apply EReal.coe_le_coe
  change c * _ ≤ a * r + b * t
  field_simp
  exact le_rfl

theorem convex_realEpigraph_add (hf : ∀ x, f x ≠ ⊥) (hg : ∀ x, g x ≠ ⊥)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g)) :
    Convex ℝ (realEpigraph (f + g)) := by
  have split {x : X} {r : ℝ} (h : f x + g x ≤ (r : EReal)) :
      ∃ u v : ℝ, (x, u) ∈ realEpigraph f ∧ (x, v) ∈ realEpigraph g ∧ u + v ≤ r := by
    obtain ⟨hx, hy⟩ := (EReal.add_ne_top_iff_ne_top₂ (hf x) (hg x)).mp
      (ne_top_of_le_ne_top (EReal.coe_ne_top _) h)
    refine ⟨(f x).toReal, (g x).toReal, EReal.le_coe_toReal hx, EReal.le_coe_toReal hy,
      EReal.coe_le_coe_iff.mp ?_⟩
    rwa [EReal.coe_add, EReal.coe_toReal hx (hf x), EReal.coe_toReal hy (hg x)]
  rintro ⟨x, r⟩ hx ⟨y, t⟩ hy a b ha hb hab
  obtain ⟨u, v, hxu, hxv, hr⟩ := split (x := x) (r := r) hx
  obtain ⟨w, z, hyw, hyz, ht⟩ := split (x := y) (r := t) hy
  have h := add_le_add (mem_realEpigraph.mp (hcf hxu hyw ha hb hab))
    (mem_realEpigraph.mp (hcg hxv hyz ha hb hab))
  refine h.trans ?_
  rw [← EReal.coe_add]
  apply EReal.coe_le_coe
  change a * u + b * w + (a * v + b * z) ≤ a * r + b * t
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hr ha) (mul_le_mul_of_nonneg_left ht hb)

theorem convex_realEpigraph_weightedSum (hw : ∀ i ∈ s, 0 ≤ w i)
    (hf : ∀ i ∈ s, 0 < w i → ∀ x, F i x ≠ ⊥)
    (hc : ∀ i ∈ s, 0 < w i → Convex ℝ (realEpigraph (F i))) :
    Convex ℝ (realEpigraph (fun x => ∑ i ∈ s, (w i : EReal) * F i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convex_epi_zero (X := X))
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hw hf hc
    simp only [Finset.sum_insert hi]
    rcases hw.1.eq_or_lt with h | h
    · simpa [← h] using ih hw.2 hf.2 hc.2
    · exact convex_realEpigraph_add (f := fun x => (w i : EReal) * F i x)
        (fun x => by simp [EReal.mul_ne_bot, h.le, hf.1 h x]) (weightedSum_ne_bot hw.2 hf.2)
        (convex_realEpigraph_const_mul h.le (hc.1 h)) (ih hw.2 hf.2 hc.2)

end Optimlib
