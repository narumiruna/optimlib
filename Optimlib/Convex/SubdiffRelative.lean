/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.RelativeInterior
public import Optimlib.Convex.SubdiffSum
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Optimlib.Duality.AffineBound

/-!
# Subgradients under a relative interior qualification

A multiplier for `L z - w = 0` separates the two support inequalities on the product
of the effective domains. Neither epigraph has to be closed or full-dimensional.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace
open Set

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal} {x u : H}

private theorem convex_realEpigraph_iff_on_domain (hf : IsProperFunction f) :
    Convex ℝ (realEpigraph f) ↔ ConvexOn ℝ (effectiveDomain f) (fun z => (f z).toReal) := by
  rw [convexOn_iff_convex_epigraph]
  apply iff_of_eq
  congr 1
  ext ⟨z, t⟩
  constructor
  · intro h
    exact ⟨mem_effectiveDomain_iff_exists_mem_realEpigraph.mpr ⟨t, h⟩,
      EReal.coe_le_coe_iff.mp ((EReal.coe_toReal_le (hf.ne_bot z)).trans h)⟩
  · rintro ⟨hz, ht⟩
    exact (EReal.le_coe_toReal hz).trans (EReal.coe_le_coe ht)

private theorem subgradient_of_support_on_domain (hf : IsProperFunction f)
    (hx : x ∈ effectiveDomain f)
    (h : ∀ z ∈ effectiveDomain f, (f x).toReal + ⟪u, z - x⟫ ≤ (f z).toReal) :
    u ∈ convexSubdiff f x := by
  refine ⟨hx, hf.ne_bot x, fun z => ?_⟩
  by_cases hz : f z = ⊤
  · rw [hz]; exact le_top
  rw [← hf.coe_toReal hx, ← hf.coe_toReal hz, ← EReal.coe_add]
  exact EReal.coe_le_coe (h z hz)

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

/-- Use the Euclidean product norm only to obtain the equality multiplier. The original
function and domain live on the ordinary product. -/
private theorem exists_graph_multiplier (L : H →L[ℝ] K) {D : Set (H × K)}
    {φ : H × K → ℝ} {p : ℝ} (hφ : ConvexOn ℝ D φ)
    (hs : ∃ a, (a, L a) ∈ intrinsicInterior ℝ D)
    (hp : ∀ z ∈ D, L z.1 = z.2 → p ≤ φ z) :
    ∃ v : K, ∀ z ∈ D, p ≤ φ z + ⟪v, L z.1 - z.2⟫ := by
  let e := WithLp.linearEquiv 2 ℝ (H × K)
  let r := (stdOrthonormalBasis ℝ K).repr
  let G := L.toLinearMap.comp (LinearMap.fst ℝ H K) - LinearMap.snd ℝ H K
  let A := (r.toLinearEquiv.toLinearMap.comp (G.comp e.toLinearMap)).toContinuousLinearMap
  let B : WithLp 2 (H × K) →L[ℝ] EuclideanSpace ℝ Empty := 0
  have hA (z) : A z = r (L (e z).1 - (e z).2) := rfl
  have hP (z) : z ∈ Mixed.polyhedron B 0 A 0 ↔ L (e z).1 = (e z).2 := by
    simp [Mixed.polyhedron, B, hA, sub_eq_zero]
  obtain ⟨a, ha⟩ := hs
  have hri : e.symm (a, L a) ∈ intrinsicInterior ℝ (e ⁻¹' D) := by
    have him : e.symm.toAffineEquiv '' D = e ⁻¹' D := e.toEquiv.image_symm_eq_preimage D
    rw [← him, e.symm.toAffineEquiv.intrinsicInterior_image]
    exact mem_image_of_mem _ ha
  obtain ⟨μ, ν, _, hν⟩ := Mixed.exists_affine_multipliers (B := B) (d := 0) (A := A) (b := 0)
    (p := p) (hφ.comp_linearMap e.toLinearMap)
    ⟨e.symm (a, L a), hri, (hP _).mpr (by rw [e.apply_symm_apply])⟩
    (fun z hz => hp (e z) hz.1 ((hP z).mp hz.2))
  refine ⟨r.symm ν, fun z hz => ?_⟩
  have h := hν (e.symm z) (show e (e.symm z) ∈ D by rwa [e.apply_symm_apply])
  rw [r.symm.inner_map_eq_flip]
  simpa [B, hA] using h

/-- The relative interior sum and chain rule. A common relative interior point gives
an exact decomposition at every common finite point, including boundary points. -/
theorem convexSubdiff_add_comp_of_ri (L : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hfx : x ∈ effectiveDomain f) (hgx : L x ∈ effectiveDomain g)
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      L a ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    convexSubdiff (f + g ∘ L) x = convexSubdiff f x + L.adjoint '' convexSubdiff g (L x) := by
  apply Subset.antisymm
  · intro u hu
    let D := effectiveDomain f ×ˢ effectiveDomain g
    let φ (z : H × K) := (f z.1).toReal + (g z.2).toReal - ⟪u, z.1⟫
    have hf' := (convex_realEpigraph_iff_on_domain hf).mp hcf
    have hg' := (convex_realEpigraph_iff_on_domain hg).mp hcg
    have hD : Convex ℝ D := hf'.1.prod hg'.1
    have hφ : ConvexOn ℝ D φ := by
      have h₁ := (hf'.comp_linearMap (LinearMap.fst ℝ H K)).subset
        (prod_subset_preimage_fst _ _) hD
      have h₂ := (hg'.comp_linearMap (LinearMap.snd ℝ H K)).subset
        (prod_subset_preimage_snd _ _) hD
      exact (h₁.add h₂).sub (((innerₗ H u).comp (LinearMap.fst ℝ H K)).concaveOn hD)
    have hs : ∃ a, (a, L a) ∈ intrinsicInterior ℝ D := by
      obtain ⟨a, ha, hLa⟩ := hcq
      unfold D
      rw [intrinsicInterior_prod_eq]
      exact ⟨a, ha, hLa⟩
    have hp : ∀ z ∈ D, L z.1 = z.2 → φ (x, L x) ≤ φ z := by
      rintro ⟨y, w⟩ ⟨hy, hw⟩ (rfl : L y = w)
      have h : f x + g (L x) + (⟪u, y - x⟫ : EReal) ≤ f y + g (L y) := hu.2.2 y
      rw [← hf.coe_toReal hfx, ← hg.coe_toReal hgx, ← hf.coe_toReal hy, ← hg.coe_toReal hw,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        inner_sub_right] at h
      dsimp only [φ]
      linarith
    obtain ⟨v, hv⟩ := exists_graph_multiplier L hφ hs hp
    refine mem_add.mpr ⟨u - L.adjoint v, subgradient_of_support_on_domain hf hfx ?_,
      L.adjoint v, ⟨v, subgradient_of_support_on_domain hg hgx ?_, rfl⟩, sub_add_cancel _ _⟩
    · intro y hy
      have h := hv (y, L x) ⟨hy, hgx⟩
      dsimp only [φ] at h
      rw [inner_sub_left, L.adjoint_inner_left, map_sub, inner_sub_right u]
      linarith
    · intro w hw
      have h := hv (x, w) ⟨hfx, hw⟩
      dsimp only [φ] at h
      rw [← neg_sub w (L x), inner_neg_right] at h
      linarith
  · rintro _ ⟨a, ha, _, ⟨b, hb, rfl⟩, rfl⟩
    apply add_convexSubdiff_subset f (g ∘ L) x
    refine mem_add.mpr ⟨a, ha, L.adjoint b, ⟨hb.1, hb.2.1, fun y => ?_⟩, rfl⟩
    rw [L.adjoint_inner_left, map_sub]
    exact hb.2.2 (L y)

/-- The exact sum rule when the relative interiors of the effective domains intersect. -/
theorem convexSubdiff_add_of_ri {g : H → EReal}
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hfx : x ∈ effectiveDomain f) (hgx : x ∈ effectiveDomain g)
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      a ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    convexSubdiff (f + g) x = convexSubdiff f x + convexSubdiff g x := by
  have h := convexSubdiff_add_comp_of_ri (ContinuousLinearMap.id ℝ H) hf hg hcf hcg hfx hgx hcq
  rw [ContinuousLinearMap.adjoint_id] at h
  exact h.trans (congrArg (convexSubdiff f x + ·) (image_id' _))

/-- For a linear composition it suffices that the range meets the relative interior
of the effective domain. The adjoint carries the supporting slopes back to the source. -/
theorem convexSubdiff_comp_linear_of_ri (L : H →L[ℝ] K) (hg : IsProperFunction g)
    (hcg : Convex ℝ (realEpigraph g)) (hgx : L x ∈ effectiveDomain g)
    (hcq : ∃ a, L a ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    convexSubdiff (g ∘ L) x = L.adjoint '' convexSubdiff g (L x) := by
  have h₀ : IsProperFunction (0 : H → EReal) :=
    ⟨fun _ => EReal.zero_ne_bot, x, EReal.zero_ne_top⟩
  have hdom : effectiveDomain (0 : H → EReal) = univ := by
    ext; simp [mem_effectiveDomain]
  have hc₀ : Convex ℝ (realEpigraph (0 : H → EReal)) := by
    rw [convex_realEpigraph_iff_on_domain h₀, hdom]
    exact convexOn_const _ convex_univ
  have hsub : convexSubdiff (0 : H → EReal) x = 0 := by
    ext u
    simp only [mem_convexSubdiff, Pi.zero_apply, and_iff_right EReal.zero_ne_top,
      and_iff_right EReal.zero_ne_bot, zero_add, EReal.coe_nonpos, mem_zero]
    constructor
    · intro h
      simpa only [add_sub_cancel_right, real_inner_self_nonpos] using h (u + x)
    · rintro rfl y
      simp
  obtain ⟨a, ha⟩ := hcq
  have ha₀ : a ∈ intrinsicInterior ℝ (effectiveDomain (0 : H → EReal)) := by
    apply interior_subset_intrinsicInterior
    rw [hdom, interior_univ]
    exact mem_univ _
  simpa only [hsub, zero_add] using
    convexSubdiff_add_comp_of_ri L h₀ hg hc₀ hcg EReal.zero_ne_top hgx ⟨a, ha₀, ha⟩

end Optimlib
