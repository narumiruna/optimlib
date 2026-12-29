module

public import Optimlib.Convex.ConvexOperations
public import Optimlib.Convex.SubdiffRelative
public import Optimlib.Variational.ConvexNormal
import Mathlib.Data.EReal.Inv

@[expose] public section

set_option autoImplicit false

open Set
open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal} {C : Set H} {x u : H} {c : ℝ}

private theorem smul_mem_convexSubdiff_const_mul (hc : 0 < c) (hu : u ∈ convexSubdiff f x) :
    c • u ∈ convexSubdiff (fun y => (c : EReal) * f y) x := by
  refine ⟨by simp [EReal.mul_ne_top, hc.le, hu.1], by simp [EReal.mul_ne_bot, hc.le, hu.2.1],
    fun y => ?_⟩
  rw [real_inner_smul_left, EReal.coe_mul,
    ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr hc.le) (EReal.coe_ne_top _)]
  exact mul_le_mul_of_nonneg_left (hu.2.2 y) (EReal.coe_nonneg.mpr hc.le)

theorem convexSubdiff_const_mul (hc : 0 < c) (f : H → EReal) (x : H) :
    convexSubdiff (fun y => (c : EReal) * f y) x = c • convexSubdiff f x := by
  ext u
  rw [mem_smul_set]
  constructor
  · intro hu
    refine ⟨c⁻¹ • u, ?_, smul_inv_smul₀ hc.ne' u⟩
    simpa only [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hc.ne', EReal.coe_one, one_mul]
      using smul_mem_convexSubdiff_const_mul (inv_pos.mpr hc) hu
  · rintro ⟨v, hv, rfl⟩
    exact smul_mem_convexSubdiff_const_mul hc hv

theorem convexSubdiff_translate (f : H → EReal) (b x : H) :
    convexSubdiff (fun y => f (y + b)) x = convexSubdiff f (x + b) := by
  ext u
  rw [mem_convexSubdiff, mem_convexSubdiff, and_congr_right_iff, and_congr_right_iff]
  intro _ _
  constructor
  · intro h y
    simpa only [sub_add_cancel, sub_add_eq_sub_sub, sub_right_comm] using h (y - b)
  · intro h y
    simpa only [add_sub_add_right_eq_sub] using h (y + b)

private theorem add_mem_convexSubdiff_add_affine (a : H) (b : ℝ) (hu : u ∈ convexSubdiff f x) :
    u + a ∈ convexSubdiff (fun y => f y + (↑(⟪a, y⟫ + b) : EReal)) x := by
  apply add_convexSubdiff_subset f (fun y => ↑(⟪a, y⟫ + b)) x
  refine mem_add.mpr ⟨u, hu, a, mem_convexSubdiff_coe_iff.mpr ?_, rfl⟩
  intro y
  rw [inner_sub_right]
  exact le_of_eq (by ring)

theorem convexSubdiff_add_affine (f : H → EReal) (a : H) (b : ℝ) (x : H) :
    convexSubdiff (fun y => f y + (↑(⟪a, y⟫ + b) : EReal)) x = convexSubdiff f x + {a} := by
  rw [add_singleton]
  ext u
  constructor
  · intro hu
    refine ⟨u + -a, ?_, neg_add_cancel_right u a⟩
    simpa only [inner_neg_left, add_assoc (f _), ← EReal.coe_add, ← neg_add,
      add_neg_cancel, EReal.coe_zero, add_zero]
      using add_mem_convexSubdiff_add_affine (-a) (-b) hu
  · rintro ⟨v, hv, rfl⟩
    exact add_mem_convexSubdiff_add_affine a b hv

theorem adjoint_image_convexSubdiff_subset_comp_affine [CompleteSpace H] [CompleteSpace K]
    (A : H →L[ℝ] K) (b : K) (g : K → EReal) (x : H) :
    A.adjoint '' convexSubdiff g (A x + b) ⊆ convexSubdiff (fun y => g (A y + b)) x := by
  rintro _ ⟨v, hv, rfl⟩
  refine ⟨hv.1, hv.2.1, fun y => ?_⟩
  rw [A.adjoint_inner_left, map_sub]
  simpa only [add_sub_add_right_eq_sub] using hv.2.2 (A y + b)

theorem convexSubdiff_comp_affine_of_ri [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    (A : H →L[ℝ] K) (b : K) (hg : IsProperFunction g) (hc : Convex ℝ (realEpigraph g))
    (hx : A x + b ∈ effectiveDomain g)
    (hri : ∃ a, A a + b ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    convexSubdiff (fun y => g (A y + b)) x = A.adjoint '' convexSubdiff g (A x + b) := by
  let e := AffineEquiv.constVAdd ℝ K b
  let φ (z : K) := g (z + b)
  have he (z : K) : e z = z + b := add_comm b z
  have hφ : IsProperFunction φ := ⟨fun z => hg.ne_bot _, A x, hx⟩
  have hcφ : Convex ℝ (realEpigraph φ) := by
    simpa only [Function.comp_def, AffineEquiv.coe_toAffineMap, he]
      using convex_realEpigraph_comp_affineMap e.toAffineMap hc
  have hriφ : ∃ a, A a ∈ intrinsicInterior ℝ (effectiveDomain φ) := by
    obtain ⟨a, ha⟩ := hri
    have him : e.symm '' effectiveDomain g = effectiveDomain φ := by
      change e.toEquiv.symm '' effectiveDomain g = _
      rw [Equiv.image_symm_eq_preimage]
      ext z
      change g (e z) ≠ ⊤ ↔ g (z + b) ≠ ⊤
      rw [he]
    refine ⟨a, ?_⟩
    rw [← him, e.symm.intrinsicInterior_image]
    exact ⟨e (A a), by rwa [he], e.symm_apply_apply _⟩
  exact (convexSubdiff_comp_linear_of_ri A hφ hcφ hx hriφ).trans
    (congrArg (A.adjoint '' ·) (convexSubdiff_translate g b (A x)))

theorem isMinOn_of_zero_mem_convexSubdiff_add_regularNormalConeAt (hC : Convex ℝ C)
    (h : 0 ∈ convexSubdiff f x + regularNormalConeAt C x) : IsMinOn f C x := by
  obtain ⟨u, hu, v, hv, huv⟩ := mem_add.mp h
  rw [eq_neg_of_add_eq_zero_right huv, mem_regularNormalConeAt_iff_of_convex hC] at hv
  refine isMinOn_iff.mpr fun y hy => le_trans (le_add_of_nonneg_right ?_) (hu.2.2 y)
  rw [EReal.coe_nonneg]
  simpa only [inner_neg_left, neg_nonpos] using hv.2 y hy

theorem isMinOn_iff_zero_mem_convexSubdiff_add_regularNormalConeAt_of_ri
    [FiniteDimensional ℝ H] (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f))
    (hC : Convex ℝ C) (hx : x ∈ C) (hfx : x ∈ effectiveDomain f)
    (hri : ∃ a ∈ intrinsicInterior ℝ C, a ∈ intrinsicInterior ℝ (effectiveDomain f)) :
    IsMinOn f C x ↔ 0 ∈ convexSubdiff f x + regularNormalConeAt C x := by
  refine ⟨fun h => ?_, isMinOn_of_zero_mem_convexSubdiff_add_regularNormalConeAt hC⟩
  have hg := isProperFunction_convexIndicator_iff.mpr ⟨x, hx⟩
  have hgx : x ∈ effectiveDomain (convexIndicator C) := by simpa
  have hfg : IsProperFunction (f + convexIndicator C) :=
    ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot y, hg.ne_bot y⟩, x, EReal.add_ne_top hfx hgx⟩
  obtain ⟨a, ha, ha'⟩ := hri
  rw [← convexSubdiff_convexIndicator hC,
    ← convexSubdiff_add_of_ri hf hg hc (convex_realEpigraph_convexIndicator hC)
      hfx hgx ⟨a, ha', by simpa using ha⟩,
    zero_mem_convexSubdiff_iff hfg, isMinOn_univ_iff]
  intro y
  by_cases hy : y ∈ C
  · simpa [hx, hy] using isMinOn_iff.mp h y hy
  · rw [Pi.add_apply, Pi.add_apply, convexIndicator_of_notMem hy, EReal.add_top_of_ne_bot (hf.ne_bot y)]
    exact le_top

end Optimlib
