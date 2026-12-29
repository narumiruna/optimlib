import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SupportingHyperplane

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem finite_jensen_witness {S : Set H} {x : H} (hx : x ∈ convexHull ℝ S)
    {f : H → ℝ} (hf : ConvexOn ℝ (convexHull ℝ S) f) :
    ∃ (ι : Type u) (_ : Fintype ι) (z : ι → H) (w : ι → ℝ),
      Fintype.card ι ≤ Module.finrank ℝ H + 1 ∧ range z ⊆ S ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • z i = x ∧ f x ≤ ∑ i, w i * f (z i) := by
  obtain ⟨ι, hι, z, w, hz, hi, hw, hs, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
  refine ⟨ι, hι, z, w, hi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _)),
    hz, hw, hs, rfl, ?_⟩
  exact hf.map_sum_le (fun i _ => (hw i).le) hs
    (fun i _ => subset_convexHull ℝ S (hz (mem_range_self i)))

theorem infeasible_subfamily {ι : Type*} {F : ι → Set H} {s : Finset ι}
    (hc : ∀ i ∈ s, Convex ℝ (F i)) (he : (⋂ i ∈ s, F i) = ∅) :
    ∃ t ⊆ s, t.card ≤ Module.finrank ℝ H + 1 ∧ (⋂ i ∈ t, F i) = ∅ := by
  by_contra! h
  exact (Convex.helly_theorem' hc h).ne_empty he

theorem singleton_checks_insufficient :
    (∀ i : Bool, Convex ℝ ({if i then 1 else 0} : Set ℝ) ∧ ({if i then 1 else 0} : Set ℝ).Nonempty) ∧
      (⋂ i : Bool, ({if i then 1 else 0} : Set ℝ)) = ∅ := by
  refine ⟨fun i => ⟨convex_singleton _, singleton_nonempty _⟩, ?_⟩
  ext x
  simp
  grind

theorem endpoint_extreme : (1 : ℝ) ∈ (Icc (0 : ℝ) 1).extremePoints ℝ := by
  apply exposedPoints_subset_extremePoints
  exact exposed_point_def.mpr ⟨right_mem_Icc.mpr zero_le_one, ContinuousLinearMap.id ℝ ℝ,
    fun _ hy => ⟨hy.2, fun h => le_antisymm hy.2 h⟩⟩

theorem segment_support_not_strict :
    ∃ v : ℝ, ‖v‖ = 1 ∧ (∀ y ∈ Icc (0 : ℝ) 1, ⟪v, y⟫ ≤ ⟪v, (1 : ℝ)⟫) ∧
      ¬ ∀ y ∈ Icc (0 : ℝ) 1, ⟪v, y⟫ < ⟪v, (1 : ℝ)⟫ := by
  have hc : Convex ℝ (Icc (0 : ℝ) 1) := convex_Icc _ _
  obtain ⟨v, hv, hn⟩ := exists_unit_regularNormalConeAt_of_mem_frontier isClosed_Icc hc
    (x := 1) (by simp [frontier_Icc zero_le_one])
  obtain ⟨hx, hsup⟩ := (mem_regularNormalConeAt_iff_of_convex hc).mp hv
  refine ⟨v, hn, ?_, fun h => (lt_irrefl _) (h 1 hx)⟩
  simpa only [inner_sub_right, sub_nonpos] using hsup

theorem proper_subspace_support (S : Submodule ℝ H) (hS : S ≠ ⊤) {x : H} (hx : x ∈ S) :
    ∃ v ∈ regularNormalConeAt (S : Set H) x, ‖v‖ = 1 := by
  apply exists_unit_regularNormalConeAt_of_mem_frontier S.isClosed_of_finiteDimensional S.convex
  exact ⟨subset_closure hx, fun hi => hS (S.eq_top_of_nonempty_interior ⟨x, hi⟩)⟩

theorem ray_strict_separation :
    ∃ v : ℝ, ‖v‖ = 1 ∧ ∃ p ∈ Ici (0 : ℝ), (∀ y ∈ Ici (0 : ℝ), ⟪v, y⟫ ≤ ⟪v, p⟫) ∧
      ⟪v, p⟫ < ⟪v, (-1 : ℝ)⟫ :=
  exists_strict_separator_of_notMem (nonempty_Ici) isClosed_Ici (convex_Ici _) (by norm_num)

theorem ray_interior_no_unit_normal :
    ¬ ∃ v ∈ regularNormalConeAt (Ici (0 : ℝ)) 1, ‖v‖ = 1 := by
  rintro ⟨v, hv, hn⟩
  have h := ((mem_regularNormalConeAt_iff_of_convex (convex_Ici _)).mp hv).2
  have h₀ := h 0 (by simp)
  have h₂ := h 2 (by norm_num)
  norm_num [Real.inner_apply] at h₀ h₂
  have : v = 0 := by linarith
  simp [this] at hn

end Optimlib.Examples.SupportingHyperplane

#print axioms Convex.radon_partition
#print axioms Convex.helly_theorem
#print axioms closure_convexHull_extremePoints
#print axioms Optimlib.exists_strict_separator_of_notMem
#print axioms Optimlib.exists_unit_regularNormalConeAt_of_mem_frontier
#print axioms Optimlib.Examples.SupportingHyperplane.finite_jensen_witness
#print axioms Optimlib.Examples.SupportingHyperplane.infeasible_subfamily
#print axioms Optimlib.Examples.SupportingHyperplane.singleton_checks_insufficient
#print axioms Optimlib.Examples.SupportingHyperplane.endpoint_extreme
#print axioms Optimlib.Examples.SupportingHyperplane.segment_support_not_strict
#print axioms Optimlib.Examples.SupportingHyperplane.proper_subspace_support
#print axioms Optimlib.Examples.SupportingHyperplane.ray_strict_separation
#print axioms Optimlib.Examples.SupportingHyperplane.ray_interior_no_unit_normal
