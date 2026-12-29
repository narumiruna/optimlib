/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Minty coordinates, inverse scales and failures of maximality -/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.MaximalMonotone

/-- Repeated inputs do not obstruct extension. Reflecting `-1, 1` about 2 forces
`0` to be mapped to `4`. -/
theorem reflected_endpoints :
    let a := fun i : ℕ => if i = 0 then (-1 : ℝ) else 1
    let b := fun i => 4 - a i
    ∃ r : ℝ, (∀ i, ‖r - b i‖ ≤ ‖0 - a i‖) ∧ r = 4 := by
  intro a b
  have h (i j : ℕ) : ‖b i - b j‖ ≤ ‖a i - a j‖ := by
    rw [show b i - b j = a j - a i by unfold b; abel, norm_sub_rev]
  obtain ⟨r, hr⟩ := exists_lipschitz_extension_point a b h 0
  refine ⟨r, hr, ?_⟩
  have hlo := hr 0
  have hhi := hr 1
  norm_num [a, b, Real.norm_eq_abs, abs_le] at hlo hhi
  linarith

/-- The full relation contains every related point but is not monotone. -/
theorem full_graph_fails_monotonicity :
    let A := fun _ : ℝ => (Set.univ : Set ℝ)
    (∀ x u, (∀ y v, v ∈ A y → 0 ≤ ⟪u - v, x - y⟫) → u ∈ A x) ∧
      ¬ IsMonotoneGraph A ∧ ¬ IsMaximalMonotoneGraph A := by
  intro A
  have hn : ¬ IsMonotoneGraph A := by
    intro h
    have hh := h (x := 1) (y := 0) (Set.mem_univ 0) (Set.mem_univ 1)
    norm_num [Real.inner_apply] at hh
  exact ⟨fun _ _ _ => Set.mem_univ _, hn, fun h => hn h.1⟩

/-- The empty graph has no positive-step resolvent values, hence is not maximal. -/
theorem empty_graph :
    let A := fun _ : ℝ => (∅ : Set ℝ)
    IsMonotoneGraph A ∧ (∀ t z, resolvent A t z = ∅) ∧ ¬ IsMaximalMonotoneGraph A := by
  intro A
  have he (t z : ℝ) : resolvent A t z = ∅ := by ext; simp [resolvent, A]
  refine ⟨fun {_ _ _ _} hu => (Set.notMem_empty _ hu).elim, he, fun hm => ?_⟩
  exact Set.not_nonempty_iff_eq_empty.mpr (he 1 0) (hm.resolvent_nonempty zero_lt_one 0)

/-- The pair `(1,2)` gives just the input `5` at scale two. -/
theorem singleton_graph :
    let A := fun x : ℝ => {u : ℝ | x = 1 ∧ u = 2}
    IsMonotoneGraph A ∧ resolvent A 2 5 = {1} ∧ resolvent A 2 1 = ∅ ∧
      ¬ IsMaximalMonotoneGraph A := by
  intro A
  have hm : IsMonotoneGraph A := by
    rintro x y u v ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    simp
  have ht : (0 : ℝ) < 2 := by norm_num
  have he : resolvent A 2 1 = ∅ := by
    ext x
    rw [mem_resolvent_iff ht]
    simp [A]
    rintro rfl
    norm_num
  refine ⟨hm, (hm.resolvent_subsingleton ht 5).eq_singleton_of_mem ⟨2, ⟨rfl, rfl⟩, ?_⟩, he, ?_⟩
  · norm_num
  · rw [isMaximalMonotoneGraph_iff_resolvent_nonempty ht]
    exact fun h => Set.not_nonempty_iff_eq_empty.mpr he (h.2 1)

/-- A singleton *domain* is different from a singleton graph. Its indicator has every
slope at the unique point and the constant resolvent recovers the entire graph. -/
theorem indicator_singleton (a : ℝ) {t : ℝ} (ht : 0 < t) :
    let A := convexSubdiff (convexIndicator ({a} : Set ℝ))
    IsMaximalMonotoneGraph A ∧ (∀ u, u ∈ A a) ∧
      (∀ z, resolvent A t z = {a}) ∧ mintyGraph (fun _ => a) t = A := by
  intro A
  have he : realEpigraph (convexIndicator ({a} : Set ℝ)) = {a} ×ˢ Set.Ici 0 := by
    ext ⟨x, r⟩
    by_cases hx : x = a <;> simp [mem_realEpigraph, hx, convexIndicator, EReal.coe_ne_top]
  have hm : IsMaximalMonotoneGraph A := by
    refine isMaximalMonotoneGraph_convexSubdiff
      (isProperFunction_convexIndicator_iff.mpr (Set.singleton_nonempty a)) ?_ ?_
    · rw [he]
      exact (convex_singleton a).prod (convex_Ici _)
    · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
      exact isClosed_singleton.prod isClosed_Ici
  have ha (u : ℝ) : u ∈ A a := by simp [A, mem_convexSubdiff_convexIndicator_iff]
  have hr (z : ℝ) : resolvent A t z = {a} :=
    (hm.1.resolvent_subsingleton ht z).eq_singleton_of_mem ((mem_resolvent_iff ht).mpr (ha _))
  exact ⟨hm, ha, hr, mintyGraph_eq_of_resolvent ht hr⟩

/-- The affine map `z ↦ z/2 + 1` corresponds at scale two to the slope `x/2 - 1`.
The forward resolvent and inverse graph computations use the same positive scale. -/
theorem affine_correspondence :
    let A := fun x : ℝ => ({x / 2 - 1} : Set ℝ)
    let J := fun z : ℝ => z / 2 + 1
    mintyGraph J 2 = A ∧ IsFirmlyNonexpansive J ∧ IsMaximalMonotoneGraph A ∧
      (∀ z, resolvent A 2 z = {J z}) ∧ resolvent A 2 4 = {3} := by
  intro A J
  have ht : (0 : ℝ) < 2 := by norm_num
  have hJ : IsFirmlyNonexpansive J := by
    intro x y
    simp only [J, Real.norm_eq_abs, sq_abs, Real.inner_apply]
    nlinarith only [sq_nonneg (x - y)]
  have he : mintyGraph J 2 = A := by
    ext x u
    simp only [mintyGraph, Set.mem_ofPred_eq, A, J, Set.mem_singleton_iff, smul_eq_mul]
    constructor <;> intro h <;> linarith
  have hr (z : ℝ) : resolvent A 2 z = {J z} := by rw [← he, resolvent_mintyGraph J ht]
  exact ⟨he, hJ, (isMaximalMonotoneGraph_iff_exists_resolvent ht).mpr ⟨J, hr, hJ⟩,
    hr, by rw [hr]; norm_num [J]⟩

/-- The equivalence itself maps the scaled affine graph to the expected function,
and its inverse maps back to the whole graph. -/
theorem affine_equiv :
    let A := fun x : ℝ => ({x / 2 - 1} : Set ℝ)
    let J := fun z : ℝ => z / 2 + 1
    let e := mintyEquiv ℝ (by norm_num : (0 : ℝ) < 2)
    ∃ (hm : IsMaximalMonotoneGraph A) (hf : IsFirmlyNonexpansive J),
      e ⟨A, hm⟩ = ⟨J, hf⟩ ∧ e.symm ⟨J, hf⟩ = ⟨A, hm⟩ := by
  intro A J e
  obtain ⟨he, hf, hm, _⟩ := affine_correspondence
  have hi : e.symm ⟨J, hf⟩ = ⟨A, hm⟩ := Subtype.ext he
  exact ⟨hm, hf, by rw [← hi, e.apply_symm_apply], hi⟩

/-- A nonexpansive (but not firmly nonexpansive) full resolvent need not come from
a monotone graph. -/
theorem reflection_not_firm :
    let J := fun z : ℝ => -z
    let A := mintyGraph J 2
    LipschitzWith 1 J ∧ (∀ z, resolvent A 2 z = {J z}) ∧
      ¬ IsFirmlyNonexpansive J ∧ ¬ IsMonotoneGraph A ∧ ¬ IsMaximalMonotoneGraph A := by
  intro J A
  have ht : (0 : ℝ) < 2 := by norm_num
  have hn : ¬ IsFirmlyNonexpansive J := by
    intro h
    have hh := h 1 0
    norm_num [J, Real.inner_apply] at hh
  have hm : ¬ IsMonotoneGraph A := fun h => hn ((isMonotoneGraph_mintyGraph_iff ht).mp h)
  exact ⟨LipschitzWith.id.neg, resolvent_mintyGraph J ht, hn, hm, fun h => hm h.1⟩

/-- Choose only the positive branch of sign at `0`. The zero-step resolvent is the
identity everywhere although the graph omits `(0,0)` and is not maximal. -/
theorem zero_step_sign :
    let s := fun x : ℝ => if x < 0 then (-1 : ℝ) else 1
    let A := fun x => ({s x} : Set ℝ)
    IsMonotoneGraph A ∧ (∀ z, resolvent A 0 z = {z}) ∧
      (∀ t : ℝ, 0 < t → resolvent A t 0 = ∅) ∧ ¬ IsMaximalMonotoneGraph A := by
  intro s A
  have hs : Monotone s := by
    intro x y hxy
    unfold s
    split_ifs <;> linarith
  have hm : IsMonotoneGraph A := by
    intro x y u v hu hv
    rw [Set.mem_singleton_iff.mp hu, Set.mem_singleton_iff.mp hv, Real.inner_apply]
    rcases le_total x y with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hs h)) (sub_nonpos.mpr h)
    · exact mul_nonneg (sub_nonneg.mpr (hs h)) (sub_nonneg.mpr h)
  have he (t : ℝ) (ht : 0 < t) : resolvent A t 0 = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr ?_
    rintro x ⟨v, hv, hx⟩
    rw [Set.mem_singleton_iff.mp hv, smul_eq_mul] at hx
    unfold s at hx
    split_ifs at hx <;> linarith
  refine ⟨hm, ?_, he, fun h => Set.not_nonempty_iff_eq_empty.mpr (he 1 zero_lt_one)
    (h.resolvent_nonempty zero_lt_one 0)⟩
  intro z
  ext x
  simp [resolvent, A, eq_comm]

end Optimlib.Examples.MaximalMonotone

#print axioms Optimlib.exists_lipschitz_extension_point
#print axioms Optimlib.IsMaximalMonotoneGraph
#print axioms Optimlib.IsMaximalMonotoneGraph.mem_of_inner_nonneg
#print axioms Optimlib.isMaximalMonotoneGraph_iff
#print axioms Optimlib.IsMonotoneGraph.isMaximalMonotoneGraph_of_resolvent_nonempty
#print axioms Optimlib.isMaximalMonotoneGraph_convexSubdiff
#print axioms Optimlib.minty_norm_sub_le_iff
#print axioms Optimlib.IsMonotoneGraph.minty_norm_sub_le
#print axioms Optimlib.IsMonotoneGraph.minty_eq_of_add_eq
#print axioms Optimlib.IsMaximalMonotoneGraph.mem_of_minty_bound
#print axioms Optimlib.mintyGraph
#print axioms Optimlib.mem_mintyGraph_iff
#print axioms Optimlib.resolvent_mintyGraph
#print axioms Optimlib.mintyGraph_eq_of_resolvent
#print axioms Optimlib.isMonotoneGraph_mintyGraph_iff
#print axioms Optimlib.IsMonotoneGraph.isFirmlyNonexpansive_resolvent
#print axioms Optimlib.IsFirmlyNonexpansive.isMaximalMonotoneGraph_mintyGraph
#print axioms Optimlib.IsMaximalMonotoneGraph.resolvent_nonempty
#print axioms Optimlib.isMaximalMonotoneGraph_iff_resolvent_nonempty
#print axioms Optimlib.IsMaximalMonotoneGraph.resolventMap
#print axioms Optimlib.IsMaximalMonotoneGraph.resolvent_eq_singleton
#print axioms Optimlib.IsMaximalMonotoneGraph.isFirmlyNonexpansive_resolventMap
#print axioms Optimlib.IsMaximalMonotoneGraph.exists_resolvent
#print axioms Optimlib.isMaximalMonotoneGraph_iff_exists_resolvent
#print axioms Optimlib.mintyEquiv
#print axioms Optimlib.Examples.MaximalMonotone.reflected_endpoints
#print axioms Optimlib.Examples.MaximalMonotone.full_graph_fails_monotonicity
#print axioms Optimlib.Examples.MaximalMonotone.empty_graph
#print axioms Optimlib.Examples.MaximalMonotone.singleton_graph
#print axioms Optimlib.Examples.MaximalMonotone.indicator_singleton
#print axioms Optimlib.Examples.MaximalMonotone.affine_correspondence
#print axioms Optimlib.Examples.MaximalMonotone.affine_equiv
#print axioms Optimlib.Examples.MaximalMonotone.reflection_not_firm
#print axioms Optimlib.Examples.MaximalMonotone.zero_step_sign
