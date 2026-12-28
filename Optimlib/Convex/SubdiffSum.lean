/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Optimlib.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

public section

set_option autoImplicit false

open scoped RealInnerProductSpace Pointwise
open Set

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f g : H → EReal} {x u : H}

/-- Subgradients add without any convexity or regularity assumption. -/
theorem add_convexSubdiff_subset (f g : H → EReal) (x : H) :
    convexSubdiff f x + convexSubdiff g x ⊆ convexSubdiff (f + g) x := by
  rintro _ ⟨v, hv, w, hw, rfl⟩
  refine ⟨EReal.add_ne_top hv.1 hw.1, EReal.add_ne_bot_iff.mpr ⟨hv.2.1, hw.2.1⟩, fun y => ?_⟩
  rw [Pi.add_apply, inner_add_left, EReal.coe_add, add_add_add_comm]
  exact add_le_add (hv.2.2 y) (hw.2.2 y)

private theorem mem_convexSubdiff_of_realEpigraph (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f)
    (h : ∀ y r, (y, r) ∈ realEpigraph f → (f x).toReal + ⟪u, y - x⟫ ≤ r) :
    u ∈ convexSubdiff f x := by
  refine ⟨hx, hf.ne_bot x, fun y => ?_⟩
  rw [← hf.coe_toReal hx, ← EReal.coe_add, ← EReal.le_of_forall_lt_iff_le]
  exact fun r hr => EReal.coe_le_coe (h y r hr.le)

/-- The common point gives a strict inequality for the separating functional on a vertical
line. This rules out vertical separating hyperplanes. -/
private theorem exists_separator [CompleteSpace H] {T : Set (H × ℝ)}
    (hg : Convex ℝ (realEpigraph g)) (hT : Convex ℝ T)
    (hle : ∀ y r q, (y, r) ∈ T → (y, q) ∈ realEpigraph g → r ≤ q)
    {a : H} {t : ℝ} (hat : (a, t) ∈ T) (ha : a ∈ effectiveDomain g)
    (hcont : ContinuousAt g a) :
    ∃ v : H, ∀ y r z q, (y, r) ∈ T → (z, q) ∈ realEpigraph g → r - q ≤ ⟪v, y - z⟫ := by
  have hdis : Disjoint (interior (realEpigraph g)) T := by
    apply disjoint_left.mpr
    rintro ⟨y, r⟩ hy hr
    have hsub : (fun q : ℝ => (y, q)) ⁻¹' realEpigraph g ⊆ Ici r := fun q hq =>
      hle y r q hr hq
    have h := interior_mono hsub
      (preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id)
        (a := r) hy)
    rw [interior_Ici] at h
    exact lt_irrefl r h
  let s := (g a).toReal + 1
  have hs : (a, s) ∈ interior (realEpigraph g) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun p : H × ℝ => g p.1) (a, s) :=
      hcont.comp_of_eq continuous_fst.continuousAt rfl
    have hlt : g a < (s : EReal) := (EReal.le_coe_toReal ha).trans_lt
      (EReal.coe_lt_coe (lt_add_one _))
    exact (hc.eventually_lt (continuous_coe_real_ereal.comp continuous_snd).continuousAt
      hlt).mono fun _ h => h.le
  obtain ⟨L, d, hL, hT'⟩ := geometric_hahn_banach_open hg.interior isOpen_interior hT hdis
  have hG : ∀ p ∈ realEpigraph g, L p ≤ d := by
    intro p hp
    apply closure_minimal (fun p hp => (hL p hp).le) (isClosed_Iic.preimage L.continuous)
    rw [hg.closure_interior_eq_closure_of_nonempty_interior ⟨_, hs⟩]
    exact subset_closure hp
  let b := -L (0, 1)
  let w := (InnerProductSpace.toDual ℝ H).symm (L.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hmap (y : H) (r : ℝ) : L (y, r) = ⟪w, y⟫ - b * r := by
    rw [show (y, r) = (y, 0) + r • ((0, 1) : H × ℝ) by simp, map_add, map_smul]
    simp [w, b, InnerProductSpace.toDual_symm_apply, mul_comm]
  have hb : 0 < b := by
    have h := (hL _ hs).trans_le (hT' _ hat)
    rw [hmap, hmap, sub_lt_sub_iff_left] at h
    by_contra! hb
    exact h.not_ge (mul_le_mul_of_nonpos_left (hle a t s hat (interior_subset hs)) hb)
  refine ⟨b⁻¹ • w, fun y r z q hr hq => ?_⟩
  have h := (hG _ hq).trans (hT' _ hr)
  rw [hmap, hmap] at h
  rw [real_inner_smul_left, inner_sub_right, le_inv_mul_iff₀ hb, mul_sub]
  linarith

/-- The Moreau–Rockafellar sum rule. Continuity of `g` is required at just one common
finite point, which may differ from the point `x` where we take subgradients. -/
theorem convexSubdiff_add [FiniteDimensional ℝ H]
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hcq : ∃ a ∈ effectiveDomain f, a ∈ effectiveDomain g ∧ ContinuousAt g a) :
    convexSubdiff (f + g) x = convexSubdiff f x + convexSubdiff g x := by
  let := FiniteDimensional.completeSpace ℝ H
  refine Subset.antisymm ?_ (add_convexSubdiff_subset f g x)
  intro u hu
  -- Subtract f from the affine lower bound on the sum to get a hypograph below g.
  let c := (f x).toReal + (g x).toReal
  let T := {p : H × ℝ | (p.1, c + ⟪u, p.1 - x⟫ - p.2) ∈ realEpigraph f}
  have hT : Convex ℝ T := by
    rintro ⟨y, r⟩ hy ⟨z, q⟩ hz a b ha hb hab
    change (a • y + b • z, c + ⟪u, a • y + b • z - x⟫ - (a * r + b * q)) ∈ realEpigraph f
    have h := hcf (x := (y, c + ⟪u, y - x⟫ - r)) hy
      (y := (z, c + ⟪u, z - x⟫ - q)) hz ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
    convert h using 2
    rw [inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_sub_right, inner_sub_right]
    linear_combination -(c - ⟪u, x⟫) * hab
  have hle (y : H) (r q : ℝ) (hr : (y, r) ∈ T) (hq : (y, q) ∈ realEpigraph g) : r ≤ q := by
    have h : f x + g x + (⟪u, y - x⟫ : EReal) ≤ ↑(c + ⟪u, y - x⟫ - r) + (q : EReal) :=
      (hu.2.2 y).trans (add_le_add hr hq)
    rw [← hf.coe_toReal hfx, ← hg.coe_toReal hgx, ← EReal.coe_add, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    dsimp only [c] at h
    linarith
  have hmem (y : H) (r : ℝ) (hr : (y, r) ∈ realEpigraph f) :
      (y, c + ⟪u, y - x⟫ - r) ∈ T := by
    change (y, c + ⟪u, y - x⟫ - (c + ⟪u, y - x⟫ - r)) ∈ realEpigraph f
    rwa [sub_sub_cancel]
  obtain ⟨a, ha, ha', hcont⟩ := hcq
  obtain ⟨v, hv⟩ := exists_separator hcg hT hle (hmem a _ (EReal.le_coe_toReal ha)) ha' hcont
  refine mem_add.mpr ⟨u - v, mem_convexSubdiff_of_realEpigraph hf hfx ?_, v,
    mem_convexSubdiff_of_realEpigraph hg hgx ?_, sub_add_cancel _ _⟩
  · intro y r hr
    have h := hv y _ x (g x).toReal (hmem y r hr) (EReal.le_coe_toReal hgx)
    rw [inner_sub_left]
    dsimp only [c] at h
    linarith
  · intro y r hr
    have h := hv x _ y r (hmem x (f x).toReal (EReal.le_coe_toReal hfx)) hr
    rw [sub_self, inner_zero_right, ← neg_sub y x, inner_neg_right] at h
    dsimp only [c] at h
    linarith

end Optimlib
