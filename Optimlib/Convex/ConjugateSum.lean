module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Optimlib.Convex.Epigraph
public import Optimlib.Convex.InfimalConvolution
public import Optimlib.Convex.RelativeInterior
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Optimlib.Duality.AffineBound

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal}

theorem fenchelConjugate_add_comp_le [CompleteSpace H] [CompleteSpace K] (L : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g) (u : H) (v : K) :
    fenchelConjugate (f + g ∘ L) u ≤ fenchelConjugate f (u - L.adjoint v) + fenchelConjugate g v := by
  refine iSup_le fun x => ?_
  have h := add_le_add (inner_sub_le_fenchelConjugate f x (u - L.adjoint v))
    (inner_sub_le_fenchelConjugate g (L x) v)
  rw [← EReal.add_sub_add_comm (.inl (hf.ne_bot x)) (.inr (hg.ne_bot _)), ← EReal.coe_add,
    inner_sub_left, L.adjoint_inner_left, sub_add_cancel] at h
  exact h

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

private theorem exists_conjugate_graph_bound (L : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      L a ∈ intrinsicInterior ℝ (effectiveDomain g))
    {u : H} {c : ℝ} (h : fenchelConjugate (f + g ∘ L) u ≤ (c : EReal)) :
    ∃ v : K, fenchelConjugate f (u - L.adjoint v) + fenchelConjugate g v ≤ (c : EReal) := by
  let D := effectiveDomain f ×ˢ effectiveDomain g
  let φ (z : H × K) := (f z.1).toReal + (g z.2).toReal - ⟪u, z.1⟫
  have hφ : ConvexOn ℝ D φ := by
    have hf' := (convex_realEpigraph_iff_on_domain hf).mp hcf
    have hg' := (convex_realEpigraph_iff_on_domain hg).mp hcg
    have hD : Convex ℝ D := hf'.1.prod hg'.1
    have h₁ := (hf'.comp_linearMap (LinearMap.fst ℝ H K)).subset
      (prod_subset_preimage_fst _ _) hD
    have h₂ := (hg'.comp_linearMap (LinearMap.snd ℝ H K)).subset
      (prod_subset_preimage_snd _ _) hD
    exact (h₁.add h₂).sub (((innerₗ H u).comp (LinearMap.fst ℝ H K)).concaveOn hD)
  let e := WithLp.linearEquiv 2 ℝ (H × K)
  let r := (stdOrthonormalBasis ℝ K).repr
  let G := L.toLinearMap.comp (LinearMap.fst ℝ H K) - LinearMap.snd ℝ H K
  let A := (r.toLinearEquiv.toLinearMap.comp (G.comp e.toLinearMap)).toContinuousLinearMap
  let B : WithLp 2 (H × K) →L[ℝ] EuclideanSpace ℝ Empty := 0
  have hA (z) : A z = r (L (e z).1 - (e z).2) := rfl
  have hP (z) : z ∈ Mixed.polyhedron B 0 A 0 ↔ L (e z).1 = (e z).2 := by
    simp [Mixed.polyhedron, B, hA, sub_eq_zero]
  obtain ⟨a, ha, hLa⟩ := hcq
  have hri : e.symm (a, L a) ∈ intrinsicInterior ℝ (e ⁻¹' D) := by
    have him : e.symm.toAffineEquiv '' D = e ⁻¹' D := e.toEquiv.image_symm_eq_preimage D
    rw [← him, e.symm.toAffineEquiv.intrinsicInterior_image]
    unfold D
    rw [intrinsicInterior_prod_eq]
    exact mem_image_of_mem _ ⟨ha, hLa⟩
  have hp (z) (hz : z ∈ (e ⁻¹' D) ∩ Mixed.polyhedron B 0 A 0) : -c ≤ φ (e z) := by
    have he := (hP z).mp hz.2
    have hb := fenchelConjugate_le_coe_iff.mp h (e z).1
    rw [Pi.add_apply, Function.comp_apply, he, ← hf.coe_toReal hz.1.1, ← hg.coe_toReal hz.1.2,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hb
    dsimp only [φ]
    linarith
  obtain ⟨μ, ν, _, hν⟩ := Mixed.exists_affine_multipliers (B := B) (d := 0) (A := A) (b := 0)
    (p := -c) (hφ.comp_linearMap e.toLinearMap)
    ⟨e.symm (a, L a), hri, (hP _).mpr (by rw [e.apply_symm_apply])⟩ hp
  refine ⟨r.symm ν, EReal.add_le_of_forall_lt fun s hs t ht => ?_⟩
  obtain ⟨x, hx⟩ := lt_iSup_iff.mp hs
  obtain ⟨y, hy⟩ := lt_iSup_iff.mp ht
  by_cases hfx : f x = ⊤
  · simp [hfx] at hx
  by_cases hgy : g y = ⊤
  · simp [hgy] at hy
  refine (add_le_add hx.le hy.le).trans ?_
  have hxy : -c ≤ φ (x, y) + ⟪r.symm ν, L x - y⟫ := by
    rw [r.symm.inner_map_eq_flip]
    simpa [B, hA] using hν (e.symm (x, y))
      (show e (e.symm (x, y)) ∈ D by rw [e.apply_symm_apply]; exact ⟨hfx, hgy⟩)
  rw [← hf.coe_toReal hfx, ← hg.coe_toReal hgy, ← EReal.coe_sub, ← EReal.coe_sub,
    ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_left, L.adjoint_inner_left]
  rw [inner_sub_right] at hxy
  dsimp only [φ] at hxy
  linarith

theorem exists_fenchelConjugate_add_comp_eq_of_ri (L : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      L a ∈ intrinsicInterior ℝ (effectiveDomain g))
    {u : H} (hu : fenchelConjugate (f + g ∘ L) u ≠ ⊤) :
    ∃ v, fenchelConjugate (f + g ∘ L) u =
      fenchelConjugate f (u - L.adjoint v) + fenchelConjugate g v := by
  have hp : IsProperFunction (f + g ∘ L) := by
    obtain ⟨a, ha, hLa⟩ := hcq
    exact ⟨fun x => EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot x, hg.ne_bot _⟩, a,
      EReal.add_ne_top (intrinsicInterior_subset ha) (intrinsicInterior_subset hLa)⟩
  obtain ⟨v, hv⟩ := exists_conjugate_graph_bound L hf hg hcf hcg hcq (EReal.le_coe_toReal hu)
  rw [EReal.coe_toReal hu (hp.fenchelConjugate_ne_bot u)] at hv
  exact ⟨v, le_antisymm (fenchelConjugate_add_comp_le L hf hg u v) hv⟩

theorem fenchelConjugate_add_comp_of_ri (L : H →L[ℝ] K)
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      L a ∈ intrinsicInterior ℝ (effectiveDomain g)) (u : H) :
    fenchelConjugate (f + g ∘ L) u =
      ⨅ v, fenchelConjugate f (u - L.adjoint v) + fenchelConjugate g v := by
  refine le_antisymm (le_iInf (fenchelConjugate_add_comp_le L hf hg u)) ?_
  by_cases hu : fenchelConjugate (f + g ∘ L) u = ⊤
  · rw [hu]; exact le_top
  obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_comp_eq_of_ri L hf hg hcf hcg hcq hu
  exact iInf_le_of_le v hv.ge

theorem exists_fenchelConjugate_add_eq_of_ri {g : H → EReal}
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      a ∈ intrinsicInterior ℝ (effectiveDomain g))
    {u : H} (hu : fenchelConjugate (f + g) u ≠ ⊤) :
    ∃ v, fenchelConjugate (f + g) u = fenchelConjugate f (u - v) + fenchelConjugate g v := by
  have h := exists_fenchelConjugate_add_comp_eq_of_ri (ContinuousLinearMap.id ℝ H)
    hf hg hcf hcg hcq (u := u) hu
  rw [ContinuousLinearMap.adjoint_id] at h
  exact h

theorem fenchelConjugate_add_of_ri {g : H → EReal}
    (hf : IsProperFunction f) (hg : IsProperFunction g)
    (hcf : Convex ℝ (realEpigraph f)) (hcg : Convex ℝ (realEpigraph g))
    (hcq : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      a ∈ intrinsicInterior ℝ (effectiveDomain g)) :
    fenchelConjugate (f + g) = infimalConvolution (fenchelConjugate f) (fenchelConjugate g) := by
  funext u
  have h := fenchelConjugate_add_comp_of_ri (ContinuousLinearMap.id ℝ H) hf hg hcf hcg hcq u
  rw [ContinuousLinearMap.adjoint_id] at h
  refine h.trans ?_
  rw [infimalConvolution, ← (Equiv.subLeft u).iInf_comp]
  simp

omit [FiniteDimensional ℝ H] in
private theorem conjugate_zero_at_zero : fenchelConjugate (0 : H → EReal) 0 = 0 := by
  simp [fenchelConjugate]

theorem exists_fenchelConjugate_comp_linear_eq_of_ri (L : H →L[ℝ] K) (hg : IsProperFunction g)
    (hcg : Convex ℝ (realEpigraph g)) (hcq : ∃ a, L a ∈ intrinsicInterior ℝ (effectiveDomain g))
    {u : H} (hu : fenchelConjugate (g ∘ L) u ≠ ⊤) :
    ∃ v, L.adjoint v = u ∧ fenchelConjugate (g ∘ L) u = fenchelConjugate g v := by
  have h₀ : IsProperFunction (0 : H → EReal) :=
    ⟨fun _ => EReal.zero_ne_bot, 0, EReal.zero_ne_top⟩
  have hdom : effectiveDomain (0 : H → EReal) = univ := by
    ext; simp [mem_effectiveDomain]
  have hc₀ : Convex ℝ (realEpigraph (0 : H → EReal)) := by
    rw [convex_realEpigraph_iff_on_domain h₀, hdom]
    exact convexOn_const _ convex_univ
  obtain ⟨a, ha⟩ := hcq
  have ha₀ : a ∈ intrinsicInterior ℝ (effectiveDomain (0 : H → EReal)) := by
    apply interior_subset_intrinsicInterior
    rw [hdom, interior_univ]; exact mem_univ _
  obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_comp_eq_of_ri L h₀ hg hc₀ hcg ⟨a, ha₀, ha⟩
    (u := u) (by rwa [zero_add])
  rw [zero_add] at hv
  have hfin := ((EReal.add_ne_top_iff_ne_top₂ (h₀.fenchelConjugate_ne_bot _)
    (hg.fenchelConjugate_ne_bot v)).mp (hv ▸ hu)).1
  have he : u - L.adjoint v = 0 := by
    let w := u - L.adjoint v
    obtain ⟨c, hc⟩ := mem_effectiveDomain_iff_exists_mem_realEpigraph.mp hfin
    by_contra hw
    have hn : ⟪w, w⟫ ≠ 0 := mt inner_self_eq_zero.mp hw
    have h := fenchelConjugate_le_coe_iff.mp hc (((c + 1) / ⟪w, w⟫) • w)
    change (↑(⟪w, ((c + 1) / ⟪w, w⟫) • w⟫ - c) : EReal) ≤ 0 at h
    rw [EReal.coe_nonpos, real_inner_smul_right, div_mul_cancel₀ _ hn] at h
    linarith
  rw [he, conjugate_zero_at_zero, zero_add] at hv
  exact ⟨v, (sub_eq_zero.mp he).symm, hv⟩

theorem fenchelConjugate_comp_linear_of_ri (L : H →L[ℝ] K) (hg : IsProperFunction g)
    (hcg : Convex ℝ (realEpigraph g)) (hcq : ∃ a, L a ∈ intrinsicInterior ℝ (effectiveDomain g))
    (u : H) : fenchelConjugate (g ∘ L) u = ⨅ v, ⨅ _ : L.adjoint v = u, fenchelConjugate g v := by
  refine le_antisymm (le_iInf₂ ?_) ?_
  · rintro v rfl
    refine iSup_le fun x => ?_
    rw [L.adjoint_inner_left]
    exact inner_sub_le_fenchelConjugate g (L x) v
  · by_cases hu : fenchelConjugate (g ∘ L) u = ⊤
    · rw [hu]; exact le_top
    obtain ⟨v, he, hv⟩ := exists_fenchelConjugate_comp_linear_eq_of_ri L hg hcg hcq hu
    exact iInf₂_le_of_le v he hv.ge

end Optimlib
