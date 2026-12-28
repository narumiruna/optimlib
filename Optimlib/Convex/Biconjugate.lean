/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic
public import Optimlib.Convex.Conjugate

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

/-- Real heights suffice to test lower semicontinuity, even at infinite values. -/
theorem lowerSemicontinuous_iff_isClosed_realEpigraph {X : Type*} [TopologicalSpace X]
    {f : X → EReal} : LowerSemicontinuous f ↔ IsClosed (realEpigraph f) := by
  constructor
  · intro hf
    exact hf.isClosed_epigraph.preimage
      (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))
  intro hc
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro a
  have h : f ⁻¹' Set.Iic a = ⋂ r : ℝ, ⋂ (_ : a < (r : EReal)),
      (fun x => (x, r)) ⁻¹' realEpigraph f := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, mem_realEpigraph,
      EReal.le_of_forall_lt_iff_le]
  rw [h]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    hc.preimage (continuous_id.prodMk continuous_const)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {f : H → EReal}

/-- The biconjugate never exceeds a proper function. -/
theorem fenchelConjugate_fenchelConjugate_le (hf : IsProperFunction f) (x : H) :
    fenchelConjugate (fenchelConjugate f) x ≤ f x := by
  apply iSup_le
  intro u
  rw [real_inner_comm]
  exact EReal.sub_le_of_le_add (fenchelYoung hf x u)

/-- A separator below the epigraph can be chosen with a strictly negative height
coefficient. The point being separated need not lie over the effective domain. -/
private theorem exists_epigraph_separator (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hcl : IsClosed (realEpigraph f))
    {p : H × ℝ} (hp : p ∉ realEpigraph f) :
    ∃ (F : StrongDual ℝ (H × ℝ)) (b : ℝ), F (0, 1) < 0 ∧
      (∀ z ∈ realEpigraph f, F z < b) ∧ b < F p := by
  obtain ⟨F, b, hF, hb⟩ := geometric_hahn_banach_closed_point hc hcl hp
  obtain ⟨y, hy⟩ := hf.nonempty
  let z := (y, (f y).toReal)
  let v : H × ℝ := (0, 1)
  have hz : z ∈ realEpigraph f := (hf.coe_toReal hy).ge
  -- The upward ray from z rules out a positive height coefficient.
  have hFv : F v ≤ 0 := by
    by_contra! hpos
    let t := (b - F z) / F v
    have ht : 0 < t := div_pos (sub_pos.mpr (hF z hz)) hpos
    have hzt : z + t • v ∈ realEpigraph f := by
      simp only [z, v, Prod.smul_mk, smul_zero, smul_eq_mul, mul_one, Prod.mk_add_mk,
        add_zero, mem_realEpigraph]
      exact (hf.coe_toReal hy).ge.trans (EReal.coe_le_coe (le_add_of_nonneg_right ht.le))
    have h := hF _ hzt
    rw [map_add, map_smul, smul_eq_mul, show t * F v = b - F z from
      div_mul_cancel₀ _ hpos.ne', add_sub_cancel] at h
    exact lt_irrefl _ h
  -- At a finite value, separation one unit below the graph gives a strict sign.
  have hout : z - v ∉ realEpigraph f := by
    simp only [z, v, Prod.mk_sub_mk, sub_zero, mem_realEpigraph, not_le]
    exact (EReal.coe_lt_coe_iff.mpr (sub_lt_self _ zero_lt_one)).trans_eq (hf.coe_toReal hy)
  obtain ⟨G, c, hG, hcG⟩ := geometric_hahn_banach_closed_point hc hcl hout
  have hGv : G v < 0 := by
    rw [map_sub] at hcG
    linarith only [hG z hz, hcG]
  -- A small positive multiple of G preserves the strict gap at p.
  obtain ⟨ε, hε, hgap⟩ := exists_pos_mul_lt (sub_pos.mpr hb) (c - G p)
  refine ⟨F + ε • G, b + ε * c, add_neg_of_nonpos_of_neg hFv (mul_neg_of_pos_of_neg hε hGv),
    fun a ha => add_lt_add (hF a ha) (mul_lt_mul_of_pos_left (hG a ha) hε), ?_⟩
  change b + ε * c < F p + ε * G p
  linarith only [hgap]

variable [FiniteDimensional ℝ H]

/-- Every point strictly below the closed convex epigraph of a proper function lies
strictly below some affine minorant. This includes points where `f x = ⊤`. -/
theorem exists_affine_minorant_of_lt (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f)
    {x : H} {r : ℝ} (hr : (r : EReal) < f x) :
    ∃ (u : H) (b : ℝ), r < ⟪u, x⟫ - b ∧ ∀ y, (↑(⟪u, y⟫ - b) : EReal) ≤ f y := by
  obtain ⟨F, b, hneg, hF, hb⟩ := exists_epigraph_separator hf hc
    (lowerSemicontinuous_iff_isClosed_realEpigraph.mp hl) (p := (x, r)) hr.not_ge
  let d := -F (0, 1)
  have hd : 0 < d := neg_pos.mpr hneg
  let u := d⁻¹ • (InnerProductSpace.toDual ℝ H).symm (F.comp (ContinuousLinearMap.inl ℝ H ℝ))
  have hrepr (y : H) (t : ℝ) : ⟪u, y⟫ - b / d - t = (F (y, t) - b) / d := by
    have heq : (y, t) = (y, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) := by simp
    rw [heq, map_add, map_smul, smul_eq_mul, real_inner_smul_left,
      InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, ← div_eq_inv_mul, ← sub_div, div_sub hd.ne']
    unfold d
    ring
  refine ⟨u, b / d, ?_, fun y => ?_⟩
  · rw [← sub_pos, hrepr]
    exact div_pos (sub_pos.mpr hb) hd
  by_cases hy : f y = ⊤
  · exact hy.symm ▸ le_top
  have h := hF (y, (f y).toReal) (hf.coe_toReal hy).ge
  refine le_trans (EReal.coe_le_coe ?_) (hf.coe_toReal hy).le
  rw [← sub_nonpos, hrepr]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) hd.le

/-- Fenchel–Moreau: a proper lower semicontinuous convex function equals its
biconjugate everywhere, including outside its effective domain. -/
theorem fenchelMoreau (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hl : LowerSemicontinuous f) : fenchelConjugate (fenchelConjugate f) = f := by
  funext x
  refine le_antisymm (fenchelConjugate_fenchelConjugate_le hf x) ?_
  by_contra! h
  obtain ⟨r, hr, hrf⟩ := EReal.exists_between_coe_real h
  obtain ⟨u, b, hru, hu⟩ := exists_affine_minorant_of_lt hf hc hl hrf
  apply hr.not_ge
  refine (EReal.coe_le_coe hru.le).trans ?_
  rw [EReal.coe_sub, real_inner_comm]
  exact (EReal.sub_le_sub le_rfl (fenchelConjugate_le_coe_iff.mpr hu)).trans
    (inner_sub_le_fenchelConjugate _ u x)

end Optimlib
