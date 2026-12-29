/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityTangent

/-!
# Lineality of the tangent cone to the SOC complementarity set

For these tangent cones `T`, the directions in both `T` and `-T` form the largest
subspace `L` with `T + L ⊆ T`. The six formulas below give the lineality part of
Chen, Ye, Zhang and Zhou (2019), Proposition 5.1.
-/

@[expose] public section

noncomputable section

open scoped NNReal Pointwise RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E

/-- Directions tangent in both signs. At complementary pairs, these directions give
exactly the lineality space, by `isGreatest_socTangentLinealitySubmodule`. -/
def socTangentLineality (x y : V) : Set (V × V) :=
  {d | d ∈ posTangentConeAt Ω (x, y) ∧ -d ∈ posTangentConeAt Ω (x, y)}

theorem mem_socTangentLineality_swap (x y d w : V) :
    (w, d) ∈ socTangentLineality y x ↔ (d, w) ∈ socTangentLineality x y := by
  simp only [socTangentLineality, Set.mem_ofPred_eq, Prod.neg_mk,
    mem_posTangentConeAt_socComplementaritySet_swap x y]

theorem zero_mem_socTangentLineality {x y : V} (hxy : (x, y) ∈ Ω) :
    0 ∈ socTangentLineality x y := by
  have h : 0 ∈ posTangentConeAt Ω (x, y) := zero_mem_tangentConeAt (subset_closure hxy)
  exact ⟨h, by rwa [neg_zero]⟩

private theorem soc_eq_zero {x : V} (hx : x ∈ secondOrderCone E) (hn : -x ∈ secondOrderCone E) :
    x = 0 := by
  by_contra h
  have hp := soc_pos_of_ne_zero hx h
  have hm := soc_pos_of_ne_zero hn (neg_ne_zero.mpr h)
  exact (neg_neg_of_pos hp).not_ge hm.le

private theorem smul_tangent {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : Set F} {x d : F} {r : ℝ} (hr : 0 ≤ r) (hd : d ∈ posTangentConeAt S x) :
    r • d ∈ posTangentConeAt S x := by
  obtain ⟨c, u, hu, hm, hc⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
  let a : ℝ≥0 := ⟨r, hr⟩
  refine mem_tangentConeAt_iff_exists_seq.mpr ⟨fun k => a * c k, u, hu, hm, ?_⟩
  simp only [mul_smul]
  exact hc.const_smul a

variable [CompleteSpace E]

/-- At an interior first point the second direction vanishes. -/
theorem mem_socTangentLineality_interior_left {x : V} (hx : ‖x.snd‖ < x.fst) (d w : V) :
    (d, w) ∈ socTangentLineality x 0 ↔ w = 0 := by
  simp [socTangentLineality, mem_posTangentConeAt_socComplementaritySet_interior_left hx]

/-- At an interior second point the first direction vanishes. -/
theorem mem_socTangentLineality_interior_right {y : V} (hy : ‖y.snd‖ < y.fst) (d w : V) :
    (d, w) ∈ socTangentLineality 0 y ↔ d = 0 := by
  rw [mem_socTangentLineality_swap y 0 w d, mem_socTangentLineality_interior_left hy]

/-- At two nonzero points the entire tangent cone is a subspace. -/
theorem mem_socTangentLineality_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (d w : V) :
    (d, w) ∈ socTangentLineality x y ↔
      ⟪d, y⟫ = 0 ∧ ⟪w, x⟫ = 0 ∧ ∃ c : ℝ, x.fst • socReflect w - y.fst • d = c • x := by
  simp only [socTangentLineality, Set.mem_ofPred_eq, Prod.neg_mk,
    mem_posTangentConeAt_socComplementaritySet_both hxy hx hy]
  refine and_iff_left_of_imp ?_
  rintro ⟨hd, hw, c, hc⟩
  refine ⟨by rw [inner_neg_left, hd, neg_zero], by rw [inner_neg_left, hw, neg_zero], -c, ?_⟩
  rw [socReflect_neg, smul_neg, smul_neg, ← neg_sub', hc, neg_smul]

private theorem left_bounds {x d w : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (h : (d, w) ∈ posTangentConeAt Ω (x, 0)) :
    0 ≤ ⟪socReflect x, d⟫ ∧ w ∈ secondOrderCone E := by
  rcases (mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp h with
    ⟨hd, rfl⟩ | ⟨hd, c, hc, rfl⟩
  · exact ⟨(mem_posTangentConeAt_soc_boundary hx hp d).mp hd, (secondOrderCone E).zero_mem⟩
  · exact ⟨hd.ge, (secondOrderCone E).smul_mem (by simp [socReflect, hx]) hc⟩

/-- At a nonzero boundary point paired with zero, the first direction is tangent
along the boundary and the second direction vanishes. -/
theorem mem_socTangentLineality_left {x : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (d w : V) :
    (d, w) ∈ socTangentLineality x 0 ↔ ⟪socReflect x, d⟫ = 0 ∧ w = 0 := by
  constructor
  · rintro ⟨h, hn⟩
    obtain ⟨hd, hw⟩ := left_bounds hx hp h
    obtain ⟨hd', hw'⟩ := left_bounds hx hp (d := -d) (w := -w) hn
    rw [inner_neg_right, neg_nonneg] at hd'
    exact ⟨le_antisymm hd' hd, soc_eq_zero hw hw'⟩
  · rintro ⟨hd, rfl⟩
    simp only [socTangentLineality, Set.mem_ofPred_eq, Prod.neg_mk,
      mem_posTangentConeAt_socComplementaritySet_left hx hp,
      mem_posTangentConeAt_soc_boundary hx hp, inner_neg_right, hd, neg_zero, le_refl,
      and_self, true_or]

/-- The reflected boundary formula with the first point at zero. -/
theorem mem_socTangentLineality_right {y : V} (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (d w : V) :
    (d, w) ∈ socTangentLineality 0 y ↔ d = 0 ∧ ⟪socReflect y, w⟫ = 0 := by
  rw [mem_socTangentLineality_swap y 0 w d, mem_socTangentLineality_left hy hp, and_comm]

/-- The tangent cone at the vertex contains no nontrivial line. -/
theorem mem_socTangentLineality_zero (d w : V) :
    (d, w) ∈ socTangentLineality 0 0 ↔ d = 0 ∧ w = 0 := by
  constructor
  · rintro ⟨h, hn⟩
    have hp := (mem_posTangentConeAt_socComplementaritySet_zero d w).mp h
    have hm := (mem_posTangentConeAt_socComplementaritySet_zero (-d) (-w)).mp hn
    exact ⟨soc_eq_zero hp.1 hm.1, soc_eq_zero hp.2.1 hm.2.1⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_mem_socTangentLineality
      ⟨(secondOrderCone E).zero_mem, (secondOrderCone E).zero_mem, inner_zero_right _⟩

private theorem add_lineality_left {x d w u v : V} (hx : x ∈ secondOrderCone E) (hne : x ≠ 0)
    (ht : (d, w) ∈ posTangentConeAt Ω (x, 0)) (hl : (u, v) ∈ socTangentLineality x 0) :
    (d + u, w + v) ∈ posTangentConeAt Ω (x, 0) := by
  rcases ((mem_secondOrderCone x).mp hx).eq_or_lt with he | hi
  · have hp := soc_pos_of_ne_zero hx hne
    obtain ⟨hu, rfl⟩ := (mem_socTangentLineality_left he.symm hp u v).mp hl
    simp only [mem_posTangentConeAt_socComplementaritySet_left he.symm hp,
      mem_posTangentConeAt_soc_boundary he.symm hp, inner_add_right, hu, add_zero] at ht ⊢
    exact ht
  · rw [mem_posTangentConeAt_socComplementaritySet_interior_left hi,
      (mem_socTangentLineality_interior_left hi u v).mp hl, add_zero]
    exact (mem_posTangentConeAt_socComplementaritySet_interior_left hi d w).mp ht

/-- Adding a lineality direction preserves tangency, even though the tangent cone
need not be convex. -/
theorem add_mem_posTangentConeAt_socComplementaritySet {x y : V} (hxy : (x, y) ∈ Ω)
    {a b : V × V} (ht : a ∈ posTangentConeAt Ω (x, y)) (hl : b ∈ socTangentLineality x y) :
    a + b ∈ posTangentConeAt Ω (x, y) := by
  obtain ⟨d, w⟩ := a
  obtain ⟨u, v⟩ := b
  rw [Prod.mk_add_mk]
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      obtain ⟨rfl, rfl⟩ := (mem_socTangentLineality_zero u v).mp hl
      rwa [add_zero, add_zero]
    rw [mem_posTangentConeAt_socComplementaritySet_swap y 0] at ht ⊢
    rw [mem_socTangentLineality_swap y 0] at hl
    exact add_lineality_left hxy.2.1 hy ht hl
  by_cases hy : y = 0
  · subst y
    exact add_lineality_left hxy.1 hx ht hl
  have hp := soc_pos_of_ne_zero hxy.1 hx
  have hq := soc_pos_of_ne_zero hxy.2.1 hy
  rw [mem_posTangentConeAt_socComplementaritySet_both hxy hp hq] at ht ⊢
  obtain ⟨hd, hw, c, hc⟩ := ht
  obtain ⟨hu, hv, r, hr⟩ := (mem_socTangentLineality_both hxy hp hq u v).mp hl
  have he : socReflect (w + v) = socReflect w + socReflect v := by
    simp [socReflect, WithLp.ext_iff, add_comm]
  refine ⟨by rw [inner_add_left, hd, hu, add_zero], by rw [inner_add_left, hw, hv, add_zero],
    c + r, ?_⟩
  rw [he, smul_add, smul_add, ← sub_add_sub_comm, hc, hr, add_smul]

/-- The lineality form of Chen, Ye, Zhang and Zhou (2019), Corollary 5.2. -/
theorem posTangentConeAt_socComplementaritySet_add_lineality {x y : V} (hxy : (x, y) ∈ Ω) :
    posTangentConeAt Ω (x, y) + socTangentLineality x y = posTangentConeAt Ω (x, y) := by
  refine Set.Subset.antisymm (Set.add_subset_iff.mpr ?_)
    (Set.subset_add_left _ (zero_mem_socTangentLineality hxy))
  exact fun _ ht _ hl => add_mem_posTangentConeAt_socComplementaritySet hxy ht hl

/-- The bidirectional tangent directions bundled as a real subspace. -/
def socTangentLinealitySubmodule {x y : V} (hxy : (x, y) ∈ Ω) : Submodule ℝ (V × V) where
  carrier := socTangentLineality x y
  zero_mem' := zero_mem_socTangentLineality hxy
  add_mem' := by
    intro a b ha hb
    refine ⟨add_mem_posTangentConeAt_socComplementaritySet hxy ha.1 hb, ?_⟩
    rw [neg_add]
    refine add_mem_posTangentConeAt_socComplementaritySet hxy ha.2 ⟨hb.2, ?_⟩
    rw [neg_neg]
    exact hb.1
  smul_mem' := by
    intro r a ha
    change r • a ∈ socTangentLineality x y
    rw [socTangentLineality, Set.mem_ofPred_eq, ← smul_neg]
    rcases le_total 0 r with hr | hr
    · exact ⟨smul_tangent hr ha.1, smul_tangent hr ha.2⟩
    · simpa only [neg_smul, smul_neg, neg_neg] using
        And.intro (smul_tangent (neg_nonneg.mpr hr) ha.2) (smul_tangent (neg_nonneg.mpr hr) ha.1)

@[simp] theorem coe_socTangentLinealitySubmodule {x y : V} (hxy : (x, y) ∈ Ω) :
    (socTangentLinealitySubmodule hxy : Set (V × V)) = socTangentLineality x y := rfl

/-- This is the largest subspace `L` satisfying `T + L ⊆ T`, the definition of
`lin T` in Chen, Ye, Zhang and Zhou (2019), Section 2. -/
theorem isGreatest_socTangentLinealitySubmodule {x y : V} (hxy : (x, y) ∈ Ω) :
    IsGreatest {L : Submodule ℝ (V × V) |
      posTangentConeAt Ω (x, y) + (L : Set (V × V)) ⊆ posTangentConeAt Ω (x, y)}
      (socTangentLinealitySubmodule hxy) := by
  refine ⟨(posTangentConeAt_socComplementaritySet_add_lineality hxy).subset, ?_⟩
  intro L hL a ha
  have hs : (L : Set (V × V)) ⊆ posTangentConeAt Ω (x, y) :=
    (Set.subset_add_right _ (zero_mem_socTangentLineality hxy).1).trans hL
  exact ⟨hs ha, hs (L.neg_mem ha)⟩

end Optimlib
