/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Optimlib.Convex.Conjugate

import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Set

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
variable {f : X → EReal} {g : Y → EReal}

/-- The Fenchel dual objective for minimizing `f x + g (A x)`. -/
noncomputable def fenchelDual (f : X → EReal) (g : Y → EReal) (A : X →ₗ[ℝ] Y) (y : Y) : EReal :=
  -fenchelConjugate f (-(A.adjoint y)) - fenchelConjugate g y

/-- Each dual value bounds the primal infimum from below, even without convexity. -/
theorem fenchelWeakDuality (A : X →ₗ[ℝ] Y) (hf : IsProperFunction f) (hg : IsProperFunction g)
    (y : Y) : fenchelDual f g A y ≤ ⨅ x, f x + g (A x) := by
  refine le_iInf fun x => ?_
  have h := add_le_add (fenchelYoung hf x (-(A.adjoint y))) (fenchelYoung hg (A x) y)
  rw [inner_neg_left, LinearMap.adjoint_inner_left, ← EReal.coe_add, neg_add_cancel,
    EReal.coe_zero, add_add_add_comm] at h
  rw [fenchelDual, ← EReal.neg_add (.inl (hf.fenchelConjugate_ne_bot _))
    (.inr (hg.fenchelConjugate_ne_bot _))]
  simpa only [sub_eq_add_neg, zero_add] using EReal.sub_le_of_le_add h

/-- Separate the epigraph of `g` from a convex set below it. The common point above `a`
forces the height coefficient to be nonzero, so the separator is an affine function. -/
private theorem exists_affine_separator {T : Set (Y × ℝ)}
    (hg : Convex ℝ (realEpigraph g)) (hT : Convex ℝ T)
    (hle : ∀ z r q, (z, r) ∈ T → (z, q) ∈ realEpigraph g → r ≤ q)
    {a : Y} {t : ℝ} (hat : (a, t) ∈ T) (ha : a ∈ effectiveDomain g)
    (hcont : ContinuousAt g a) :
    ∃ (y : Y) (k : ℝ), fenchelConjugate g y ≤ (k : EReal) ∧
      ∀ z r, (z, r) ∈ T → r ≤ ⟪y, z⟫ - k := by
  let := FiniteDimensional.completeSpace ℝ Y
  have hdis : Disjoint (interior (realEpigraph g)) T := by
    apply disjoint_left.mpr
    rintro ⟨z, r⟩ hz hr
    have hsub : (fun q : ℝ => (z, q)) ⁻¹' realEpigraph g ⊆ Ici r := fun q hq =>
      hle z r q hr hq
    have h := interior_mono hsub
      (preimage_interior_subset_interior_preimage (continuous_const.prodMk continuous_id)
        (a := r) hz)
    rw [interior_Ici] at h
    exact lt_irrefl r h
  let s := (g a).toReal + 1
  have hs : (a, s) ∈ interior (realEpigraph g) := by
    apply mem_interior_iff_mem_nhds.mpr
    have hc : ContinuousAt (fun p : Y × ℝ => g p.1) (a, s) :=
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
  let w := (InnerProductSpace.toDual ℝ Y).symm (L.comp (ContinuousLinearMap.inl ℝ Y ℝ))
  have hmap (z : Y) (r : ℝ) : L (z, r) = ⟪w, z⟫ - b * r := by
    rw [show (z, r) = (z, 0) + r • ((0, 1) : Y × ℝ) by simp, map_add, map_smul]
    simp [w, b, InnerProductSpace.toDual_symm_apply, mul_comm]
  have hb : 0 < b := by
    have h := (hL _ hs).trans_le (hT' _ hat)
    rw [hmap, hmap, sub_lt_sub_iff_left] at h
    by_contra! hb
    exact h.not_ge (mul_le_mul_of_nonpos_left (hle a t s hat (interior_subset hs)) hb)
  refine ⟨b⁻¹ • w, b⁻¹ * d, fenchelConjugate_le_coe_iff.mpr ?_, ?_⟩
  · intro z
    rw [← EReal.le_of_forall_lt_iff_le]
    intro q hq
    apply EReal.coe_le_coe
    rw [real_inner_smul_left, ← mul_sub, inv_mul_le_iff₀ hb, sub_le_comm, ← hmap]
    exact hG (z, q) hq.le
  · intro z r hr
    rw [real_inner_smul_left, ← mul_sub, le_inv_mul_iff₀ hb, le_sub_comm, ← hmap]
    exact hT' (z, r) hr

/-- Fenchel–Rockafellar duality with dual attainment. The continuity qualification gives
an upper bound on the primal infimum, so `hfin` only needs to exclude `⊥`. Neither primal
attainment nor lower semicontinuity is required. -/
theorem fenchelRockafellar (A : X →ₗ[ℝ] Y) (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ x ∈ effectiveDomain f, A x ∈ effectiveDomain g ∧ ContinuousAt g (A x))
    (hfin : (⨅ x, f x + g (A x)) ≠ ⊥) :
    (⨅ x, f x + g (A x)) = (⨆ y, fenchelDual f g A y) ∧
      ∃ y, fenchelDual f g A y = ⨅ x, f x + g (A x) := by
  obtain ⟨a, ha, ha', hcont⟩ := hcq
  let c := (⨅ x, f x + g (A x)).toReal
  have hc : (c : EReal) = ⨅ x, f x + g (A x) :=
    EReal.coe_toReal (ne_top_of_le_ne_top (EReal.add_ne_top ha ha')
      (iInf_le (fun x => f x + g (A x)) a)) hfin
  -- Reflect the epigraph of f about height c/2 and map its first coordinate by A.
  let T := (fun p : X × ℝ => (A p.1, c - p.2)) '' realEpigraph f
  have hT : Convex ℝ T := by
    rintro _ ⟨⟨x, r⟩, hx, rfl⟩ _ ⟨⟨z, q⟩, hz, rfl⟩ u v hu hv huv
    refine ⟨_, hcf hx hz hu hv huv, ?_⟩
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, map_add, map_smul]
    congr 1
    linear_combination -c * huv
  have hle (z : Y) (r q : ℝ) (hr : (z, r) ∈ T) (hq : (z, q) ∈ realEpigraph g) : r ≤ q := by
    obtain ⟨⟨x, t⟩, ht, heq⟩ := hr
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rw [sub_le_iff_le_add, ← EReal.coe_le_coe_iff, EReal.coe_add, hc, add_comm]
    exact (iInf_le (fun x => f x + g (A x)) x).trans (add_le_add ht hq)
  have hmem (x : X) (t : ℝ) (ht : f x ≤ (t : EReal)) : (A x, c - t) ∈ T :=
    ⟨(x, t), ht, rfl⟩
  obtain ⟨y, k, hg', hy⟩ := exists_affine_separator hcg hT hle
    (hmem a _ (EReal.le_coe_toReal ha)) ha' hcont
  have hf' : fenchelConjugate f (-(A.adjoint y)) ≤ (↑(-k - c) : EReal) := by
    apply fenchelConjugate_le_coe_iff.mpr
    intro x
    rw [inner_neg_left, LinearMap.adjoint_inner_left, ← EReal.le_of_forall_lt_iff_le]
    intro t ht
    apply EReal.coe_le_coe
    linarith only [hy _ _ (hmem x t ht.le)]
  have hw := fenchelWeakDuality A hf hg
  have heq : fenchelDual f g A y = ⨅ x, f x + g (A x) := by
    refine le_antisymm (hw y) ?_
    refine le_trans ?_ (EReal.sub_le_sub (EReal.neg_le_neg_iff.mpr hf') hg')
    rw [← EReal.coe_neg, ← EReal.coe_sub, show -(-k - c) - k = c by ring, hc]
  exact ⟨le_antisymm (heq.ge.trans (le_iSup _ y)) (iSup_le hw), y, heq⟩

end Optimlib
