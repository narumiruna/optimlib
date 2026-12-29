import Optimlib

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ConjugateSum

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private noncomputable def axis (i : Fin 2) : Submodule ℝ Plane := (EuclideanSpace.proj i).ker

private theorem axis_ri (i : Fin 2) :
    (0 : Plane) ∈ intrinsicInterior ℝ (effectiveDomain (convexIndicator (axis i : Set Plane))) := by
  rw [effectiveDomain_convexIndicator]
  have h : affineSpan ℝ (axis i : Set Plane) ≤ (axis i).toAffineSubspace :=
    affineSpan_le.mpr (Subset.refl _)
  exact mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨(axis i).zero_mem,
    mem_of_superset self_mem_nhdsWithin h⟩

private theorem axis_proper (i : Fin 2) : IsProperFunction (convexIndicator (axis i : Set Plane)) :=
  isProperFunction_convexIndicator_iff.mpr ⟨0, (axis i).zero_mem⟩

theorem complementary_axes (u : Plane) :
    let f := convexIndicator (axis 0 : Set Plane)
    let g := convexIndicator (axis 1 : Set Plane)
    fenchelConjugate (f + g) u = 0 ∧
    infimalConvolution (fenchelConjugate f) (fenchelConjugate g) u = 0 ∧
    ∃ v, fenchelConjugate f (u - v) + fenchelConjugate g v = 0 := by
  intro f g
  have hf := convex_realEpigraph_convexIndicator (axis 0).convex
  have hg := convex_realEpigraph_convexIndicator (axis 1).convex
  have h : fenchelConjugate (f + g) u = 0 := by
    refine le_antisymm (iSup_le fun x => ?_) ?_
    · by_cases hx : x ∈ axis 0
      · by_cases hy : x ∈ axis 1
        · have he : x = 0 := by
            apply PiLp.ext
            intro i
            fin_cases i
            · exact hx
            · exact hy
          simp [he, f, g]
        · simp [f, g, hx, hy]
      · rw [Pi.add_apply, show f x = ⊤ from convexIndicator_of_notMem hx,
          EReal.top_add_of_ne_bot ((axis_proper 1).ne_bot _)]
        simp
    · simpa [f, g] using inner_sub_le_fenchelConjugate (f + g) 0 u
  have hri := fenchelConjugate_add_of_ri (axis_proper 0) (axis_proper 1) hf hg
    ⟨0, axis_ri 0, axis_ri 1⟩
  obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_eq_of_ri (axis_proper 0) (axis_proper 1) hf hg
    ⟨0, axis_ri 0, axis_ri 1⟩ (u := u) (h.trans_ne EReal.zero_ne_top)
  exact ⟨h, (congrFun hri u).symm.trans h, v, hv.symm.trans h⟩

theorem dual_attained_without_primal_minimizer :
    let L : ℝ →L[ℝ] ℝ := 0
    let f := fun x : ℝ => if 0 < x then (x : EReal) else ⊤
    let g := convexIndicator ({0} : Set ℝ)
    (∀ x, 0 < (f + g ∘ L) x) ∧ fenchelConjugate (f + g ∘ L) 0 = 0 ∧
    (⨅ v, fenchelConjugate f (0 - L.adjoint v) + fenchelConjugate g v) = 0 ∧
    ∃ v, fenchelConjugate f (0 - L.adjoint v) + fenchelConjugate g v = 0 := by
  intro L f g
  have hd : effectiveDomain f = Ioi 0 := by
    ext x
    by_cases hx : 0 < x <;> simp [f, mem_effectiveDomain, hx]
  have hf : IsProperFunction f := by
    refine ⟨fun x => ?_, 1, by simp [hd]⟩
    unfold f
    split <;> simp
  have hc : Convex ℝ (realEpigraph f) := by
    rw [convex_realEpigraph_iff_on_domain hf, hd]
    exact (convexOn_id (convex_Ioi _)).congr fun x hx => by simp [f, mem_Ioi.mp hx]
  have hg : IsProperFunction g := isProperFunction_convexIndicator_iff.mpr (singleton_nonempty _)
  have hcg : Convex ℝ (realEpigraph g) := convex_realEpigraph_convexIndicator (convex_singleton _)
  have hri : ∃ a ∈ intrinsicInterior ℝ (effectiveDomain f),
      L a ∈ intrinsicInterior ℝ (effectiveDomain g) := by
    refine ⟨1, interior_subset_intrinsicInterior ?_, ?_⟩
    · simp [hd]
    · simp [L, g, intrinsicInterior_singleton]
  have hpos (x : ℝ) : 0 < (f + g ∘ L) x := by
    by_cases hx : 0 < x <;> simp [L, f, g, hx]
  have hz : fenchelConjugate (f + g ∘ L) 0 = 0 := by
    refine le_antisymm ?_ (EReal.le_of_forall_lt_iff_le.mp fun r hr => ?_)
    · rw [← EReal.coe_zero, fenchelConjugate_le_coe_iff]
      exact fun x => by simpa using (hpos x).le
    · rw [EReal.coe_nonneg]
      by_contra! hr'
      have hx : 0 < -r / 2 := by linarith
      have h := fenchelConjugate_le_coe_iff.mp hr.le (-r / 2)
      simp [f, g, L, hx, -EReal.coe_neg] at h
      linarith
  obtain ⟨v, hv⟩ := exists_fenchelConjugate_add_comp_eq_of_ri L hf hg hc hcg hri
    (u := 0) (hz.trans_ne EReal.zero_ne_top)
  exact ⟨hpos, hz, (fenchelConjugate_add_comp_of_ri L hf hg hc hcg hri 0).symm.trans hz,
    v, hv.symm.trans hz⟩

theorem negative_linear_scale :
    let L := (-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let g : ℝ → EReal := fun x => ↑x
    fenchelConjugate (g ∘ L) (-2) = 0 ∧
    ∃ v, L.adjoint v = -2 ∧ fenchelConjugate g v = 0 := by
  intro L g
  have hg : IsProperFunction g := isProperFunction_coe id
  have hc : Convex ℝ (realEpigraph g) := convex_realEpigraph_coe_iff.mpr (convexOn_id convex_univ)
  have hri : L 0 ∈ intrinsicInterior ℝ (effectiveDomain g) := by
    apply interior_subset_intrinsicInterior
    simp [g, effectiveDomain]
  have hz : fenchelConjugate (g ∘ L) (-2) = 0 := by
    simp only [fenchelConjugate, Real.inner_apply]
    simp [L, g, -EReal.coe_neg, -EReal.coe_mul]
  obtain ⟨v, hv, he⟩ := exists_fenchelConjugate_comp_linear_eq_of_ri L hg hc ⟨0, hri⟩
    (u := -2) (hz.trans_ne EReal.zero_ne_top)
  exact ⟨hz, v, hv, he.symm.trans hz⟩

theorem empty_adjoint_fiber :
    let L : ℝ →L[ℝ] Plane := 0
    fenchelConjugate (convexIndicator (axis 0 : Set Plane) ∘ L) 1 = ⊤ := by
  intro L
  rw [fenchelConjugate_comp_linear_of_ri L (axis_proper 0)
    (convex_realEpigraph_convexIndicator (axis 0).convex) ⟨0, by rw [map_zero]; exact axis_ri 0⟩]
  simp [L]

private noncomputable def negRoot (x : ℝ) : EReal := if 0 ≤ x then ↑(-Real.sqrt x) else ⊤

private theorem negRoot_convex : Convex ℝ (realEpigraph negRoot) := by
  have hc : ConcaveOn ℝ (Ici 0) Real.sqrt := by
    refine ⟨convex_Ici _, fun x hx y hy a b ha hb hab => ?_⟩
    have hs : ConvexOn ℝ univ (fun t : ℝ => t ^ 2) := Even.convexOn_pow even_two
    have h := hs.2 (mem_univ (Real.sqrt x)) (mem_univ (Real.sqrt y)) ha hb hab
    dsimp only at h
    rw [Real.sq_sqrt hx, Real.sq_sqrt hy] at h
    exact Real.le_sqrt_of_sq_le h
  have he : realEpigraph negRoot = {p : ℝ × ℝ | p.1 ∈ Ici 0 ∧ -Real.sqrt p.1 ≤ p.2} := by
    ext ⟨x, t⟩
    by_cases hx : 0 ≤ x <;> simp [mem_realEpigraph, negRoot, hx, -EReal.coe_neg]
  rw [he]
  exact hc.neg.convex_epigraph

private theorem negRoot_positive_dual (v : ℝ) : 0 < fenchelConjugate negRoot v := by
  by_contra! h
  rw [← EReal.coe_zero, fenchelConjugate_le_coe_iff] at h
  have hlim : Tendsto (fun t : ℝ => v * t) (𝓝[>] 0) (𝓝 (v * 0)) :=
    continuous_const.mul continuous_id |>.continuousWithinAt
  have hv : v * 0 ≤ -1 := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    have ht' := h (t ^ 2)
    rw [Real.inner_apply, negRoot, ite_eq_left (sq_nonneg _), Real.sqrt_sq ht₀.le,
      EReal.coe_le_coe_iff] at ht'
    apply le_of_mul_le_mul_right _ ht₀
    linarith
  norm_num at hv

theorem zero_map_unattained :
    let L : ℝ →L[ℝ] ℝ := 0
    IsProperFunction negRoot ∧ Convex ℝ (realEpigraph negRoot) ∧
    (¬ ∃ a, L a ∈ intrinsicInterior ℝ (effectiveDomain negRoot)) ∧
    fenchelConjugate (negRoot ∘ L) 0 = 0 ∧
    (⨅ v, ⨅ _ : L.adjoint v = 0, fenchelConjugate negRoot v) = 0 ∧
    ¬ ∃ v, L.adjoint v = 0 ∧ fenchelConjugate (negRoot ∘ L) 0 = fenchelConjugate negRoot v := by
  intro L
  have hd : effectiveDomain negRoot = Ici 0 := by
    ext x
    by_cases hx : 0 ≤ x <;> simp [mem_effectiveDomain, negRoot, hx, -EReal.coe_neg]
  have hz : fenchelConjugate (negRoot ∘ L) 0 = 0 := by simp [fenchelConjugate, L, negRoot]
  refine ⟨⟨fun x => ?_, 0, by simp [hd]⟩, negRoot_convex, ?_, hz, ?_, ?_⟩
  · unfold negRoot
    split <;> simp [-EReal.coe_neg]
  · rintro ⟨a, ha⟩
    have hri : (0 : ℝ) ∈ intrinsicInterior ℝ (Ici 0) := by simpa [L, hd] using ha
    obtain ⟨z, hz', r, s, hr, hs, _, he⟩ := exists_openSegment_of_mem_intrinsicInterior hri
      (show (1 : ℝ) ∈ Ici 0 by simp)
    rw [smul_eq_mul, smul_eq_mul, mul_one] at he
    exact (add_pos_of_pos_of_nonneg hr (mul_nonneg hs.le hz')).ne' he
  · refine le_antisymm (EReal.le_of_forall_lt_iff_le.mp fun ε hε => ?_)
      (le_iInf₂ fun v _ => (negRoot_positive_dual v).le)
    refine iInf₂_le_of_le (-1 / ε) (by simp [L]) (fenchelConjugate_le_coe_iff.mpr fun x => ?_)
    rw [negRoot]
    split
    · rename_i hx
      rw [EReal.coe_le_coe_iff, Real.inner_apply, div_mul_eq_mul_div, sub_le_iff_le_add,
        div_le_iff₀ (EReal.coe_pos.mp hε)]
      nlinarith [Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - ε)]
    · exact le_top
  · rintro ⟨v, _, hv⟩
    exact (negRoot_positive_dual v).ne (hz.symm.trans hv)

end Optimlib.Examples.ConjugateSum

#print axioms Optimlib.fenchelConjugate_add_comp_le
#print axioms Optimlib.exists_fenchelConjugate_add_comp_eq_of_ri
#print axioms Optimlib.fenchelConjugate_add_comp_of_ri
#print axioms Optimlib.exists_fenchelConjugate_add_eq_of_ri
#print axioms Optimlib.fenchelConjugate_add_of_ri
#print axioms Optimlib.exists_fenchelConjugate_comp_linear_eq_of_ri
#print axioms Optimlib.fenchelConjugate_comp_linear_of_ri
#print axioms Optimlib.Examples.ConjugateSum.complementary_axes
#print axioms Optimlib.Examples.ConjugateSum.dual_attained_without_primal_minimizer
#print axioms Optimlib.Examples.ConjugateSum.negative_linear_scale
#print axioms Optimlib.Examples.ConjugateSum.empty_adjoint_fiber
#print axioms Optimlib.Examples.ConjugateSum.zero_map_unattained
