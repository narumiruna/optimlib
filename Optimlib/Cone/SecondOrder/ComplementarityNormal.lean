/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityRegularTangent
public import Optimlib.Cone.SecondOrder.ProjectionGraph

/-!
# Regular and Clarke normals to the SOC complementarity set

Transport tangents from the ordinary product to the Hilbert product. Regular normals
are polar to the full tangent cone, while Clarke normals annihilate its lineality.
The formulas hold in every finite spatial dimension. In dimension zero only the
interior axes and the vertex occur.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E
local notation "Ω₂" => socComplementarityPairs E
local notation "pair" => (WithLp.toLp 2 : V × V → WithLp 2 (V × V))

theorem mem_posTangentConeAt_socComplementarityPairs_iff {x y : V} (hxy : (x, y) ∈ Ω)
    (d w : V) :
    pair (d, w) ∈ posTangentConeAt Ω₂ (pair (x, y)) ↔ (d, w) ∈ posTangentConeAt Ω (x, y) := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm
  have him : e '' Ω = Ω₂ := by rw [e.image_eq_preimage_symm]; rfl
  rw [← him]
  exact mem_posTangentConeAt_image_iff e hxy (d, w)

/-- Reindex both the moving base points and the perturbed directions. -/
theorem mem_clarkeTangentConeAt_socComplementarityPairs_iff (x y d w : V) :
    pair (d, w) ∈ clarkeTangentConeAt Ω₂ (pair (x, y)) ↔
      (d, w) ∈ clarkeTangentConeAt Ω (x, y) := by
  have ht := WithLp.prod_continuous_toLp 2 V V
  have hf := WithLp.prod_continuous_ofLp 2 V V
  constructor
  · intro h
    refine ⟨h.1, fun z hz hm t hs => ?_⟩
    obtain ⟨u, hu, hS⟩ := h.2 (pair ∘ z) ((ht.tendsto _).comp hz) hm t hs
    exact ⟨WithLp.ofLp ∘ u, (hf.tendsto _).comp hu, hS⟩
  · intro h
    refine ⟨h.1, fun z hz hm t hs => ?_⟩
    obtain ⟨u, hu, hS⟩ := h.2 (WithLp.ofLp ∘ z) ((hf.tendsto _).comp hz) hm t hs
    exact ⟨pair ∘ u, (ht.tendsto _).comp hu, hS⟩

private theorem pair_inner (a b d w : V) :
    ⟪pair (a, b), pair (d, w)⟫ = ⟪a, d⟫ + ⟪b, w⟫ :=
  WithLp.prod_inner_apply _ _

private theorem complementary_zero {x : V} (hx : ‖x.snd‖ ≤ x.fst) : (x, 0) ∈ Ω :=
  ⟨(mem_secondOrderCone _).mpr hx, (secondOrderCone E).zero_mem, inner_zero_right _⟩

private theorem annihilates_hyperplane_iff (a r : V) :
    (∀ d : V, ⟪r, d⟫ = 0 → ⟪a, d⟫ = 0) ↔ ∃ τ : ℝ, a = τ • r := by
  have h := Submodule.mem_orthogonal' (Submodule.span ℝ {r})ᗮ a
  rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at h
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right] at h
  exact h.symm.trans (exists_congr fun _ => eq_comm)

private theorem clarke_of_regular {x y a b : V}
    (hn : pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, y))) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, y)) :=
  ⟨hn.1, fun _ ht => inner_nonpos_of_mem_regularNormalConeAt hn
    (clarkeTangentConeAt_subset_posTangentConeAt _ _ ht)⟩

variable [FiniteDimensional ℝ E]

/-- Polar test using the original first-order tangent, without a coderivative. -/
theorem mem_regularNormalConeAt_socComplementarityPairs_iff {x y : V} (hxy : (x, y) ∈ Ω)
    (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, y)) ↔
      ∀ d w : V, (d, w) ∈ posTangentConeAt Ω (x, y) → ⟪a, d⟫ + ⟪b, w⟫ ≤ 0 := by
  have h : pair (x, y) ∈ Ω₂ := hxy
  rw [regularNormalConeAt_eq_conePolar h, SetLike.mem_coe, mem_conePolar]
  constructor
  · intro hn d w ht
    rw [← pair_inner]
    exact hn _ ((mem_posTangentConeAt_socComplementarityPairs_iff hxy d w).mpr ht)
  · rintro hn ⟨⟨d, w⟩⟩ ht
    rw [pair_inner]
    exact hn d w ((mem_posTangentConeAt_socComplementarityPairs_iff hxy d w).mp ht)

/-- The graph-normal convention sends a normal `(a,b)` to input `-b-a` and output `-b`. -/
theorem mem_regularNormalConeAt_socComplementarityPairs_iff_coderivative {x y : V}
    (hxy : (x, y) ∈ Ω) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, y)) ↔
      -b ∈ socProjectionRegularCoderivative (x - y) (-b - a) := by
  rw [mem_socProjectionRegularCoderivative_iff_normal hxy, sub_sub_cancel, neg_neg]

/-- The Clarke polar inequalities in opposite directions are equivalent to orthogonality. -/
theorem mem_clarkeNormalConeAt_socComplementarityPairs_iff {x y : V} (hxy : (x, y) ∈ Ω)
    (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, y)) ↔
      ∀ d w : V, (d, w) ∈ socTangentLineality x y → ⟪a, d⟫ + ⟪b, w⟫ = 0 := by
  have ht (d w : V) :
      pair (d, w) ∈ clarkeTangentConeAt Ω₂ (pair (x, y)) ↔ (d, w) ∈ socTangentLineality x y := by
    rw [mem_clarkeTangentConeAt_socComplementarityPairs_iff,
      clarkeTangentConeAt_socComplementaritySet hxy]
    rfl
  rw [mem_clarkeNormalConeAt_iff, and_iff_right (show pair (x, y) ∈ Ω₂ from hxy)]
  constructor
  · intro hn d w hd
    have hm : (-d, -w) ∈ socTangentLineality x y := (socTangentLinealitySubmodule hxy).neg_mem hd
    have hp := hn _ ((ht d w).mpr hd)
    have hq := hn _ ((ht (-d) (-w)).mpr hm)
    rw [pair_inner] at hp
    rw [pair_inner, inner_neg_right, inner_neg_right, ← neg_add, neg_nonpos] at hq
    exact le_antisymm hp hq
  · rintro hn ⟨⟨d, w⟩⟩ hd
    rw [pair_inner]
    exact (hn d w ((ht d w).mp hd)).le

theorem mem_regularNormalConeAt_socComplementarityPairs_swap {x y : V} (hxy : (x, y) ∈ Ω)
    (a b : V) :
    pair (b, a) ∈ regularNormalConeAt Ω₂ (pair (y, x)) ↔
      pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, y)) := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_iff
      ((mem_socComplementaritySet_swap x y).mpr hxy),
    mem_regularNormalConeAt_socComplementarityPairs_iff hxy]
  simp only [mem_posTangentConeAt_socComplementaritySet_swap x y, add_comm (⟪b, _⟫)]
  exact forall_comm

theorem mem_clarkeNormalConeAt_socComplementarityPairs_swap {x y : V} (hxy : (x, y) ∈ Ω)
    (a b : V) :
    pair (b, a) ∈ clarkeNormalConeAt Ω₂ (pair (y, x)) ↔
      pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, y)) := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_iff
      ((mem_socComplementaritySet_swap x y).mpr hxy),
    mem_clarkeNormalConeAt_socComplementarityPairs_iff hxy]
  simp only [mem_socTangentLineality_swap x y, add_comm (⟪b, _⟫)]
  exact forall_comm

/-- On an interior axis the normal has only the other component. -/
theorem mem_clarkeNormalConeAt_socComplementarityPairs_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, 0)) ↔ a = 0 := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_iff (complementary_zero hx.le)]
  simp only [mem_socTangentLineality_interior_left hx, forall_eq, inner_zero_right, add_zero]
  exact ⟨fun h => real_inner_self_nonpos.mp (h a).le, by rintro rfl d; exact inner_zero_left _⟩

theorem mem_clarkeNormalConeAt_socComplementarityPairs_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (0, y)) ↔ b = 0 := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.le),
    mem_clarkeNormalConeAt_socComplementarityPairs_interior_left hy]

theorem mem_regularNormalConeAt_socComplementarityPairs_interior_left {x : V}
    (hx : ‖x.snd‖ < x.fst) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, 0)) ↔ a = 0 := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_iff (complementary_zero hx.le)]
  simp only [mem_posTangentConeAt_socComplementaritySet_interior_left hx, forall_eq,
    inner_zero_right, add_zero]
  exact ⟨fun h => real_inner_self_nonpos.mp (h a), by rintro rfl d; simp⟩

theorem mem_regularNormalConeAt_socComplementarityPairs_interior_right {y : V}
    (hy : ‖y.snd‖ < y.fst) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (0, y)) ↔ b = 0 := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.le),
    mem_regularNormalConeAt_socComplementarityPairs_interior_left hy]

/-- At the vertex the lineality space is zero, so every pair is a Clarke normal. -/
theorem mem_clarkeNormalConeAt_socComplementarityPairs_zero (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (0, 0)) := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_iff (complementary_zero (by simp))]
  intro d w h
  obtain ⟨rfl, rfl⟩ := (mem_socTangentLineality_zero d w).mp h
  simp

/-- The two axes determine the polar at the vertex by SOC self-duality. -/
theorem mem_regularNormalConeAt_socComplementarityPairs_zero (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (0, 0)) ↔
      -a ∈ secondOrderCone E ∧ -b ∈ secondOrderCone E := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_iff (complementary_zero (by simp)),
    mem_secondOrderCone_iff_inner_nonneg E (-a), mem_secondOrderCone_iff_inner_nonneg E (-b)]
  simp only [mem_posTangentConeAt_socComplementaritySet_zero, inner_neg_left, neg_nonneg]
  constructor
  · intro h
    constructor
    · intro d hd
      simpa using h d 0 ⟨hd, (secondOrderCone E).zero_mem, inner_zero_right _⟩
    · intro w hw
      simpa using h 0 w ⟨(secondOrderCone E).zero_mem, hw, inner_zero_left _⟩
  · rintro ⟨ha, hb⟩ d w hd
    exact add_nonpos (ha d hd.1) (hb w hd.2.1)

/-- On a single boundary the first component is any multiple of the reflection. -/
theorem mem_clarkeNormalConeAt_socComplementarityPairs_left {x : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, 0)) ↔
      ∃ τ : ℝ, a = τ • socReflect x := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_iff (complementary_zero hx.ge),
    ← annihilates_hyperplane_iff]
  simp only [mem_socTangentLineality_left hx hp, and_comm (b := _ = (0 : V)),
    and_imp, forall_eq, inner_zero_right, add_zero]

theorem mem_clarkeNormalConeAt_socComplementarityPairs_right {y : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (0, y)) ↔
      ∃ τ : ℝ, b = τ • socReflect y := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.ge),
    mem_clarkeNormalConeAt_socComplementarityPairs_left hy hp]

/-- The inward direction fixes the sign of the multiplier. The reflected-ray
branch gives a separate inequality on the other normal component. -/
theorem mem_regularNormalConeAt_socComplementarityPairs_left {x : V}
    (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, 0)) ↔
      (∃ τ : ℝ, 0 ≤ τ ∧ a = -τ • socReflect x) ∧ ⟪b, socReflect x⟫ ≤ 0 := by
  constructor
  · intro hn
    obtain ⟨τ, rfl⟩ := (mem_clarkeNormalConeAt_socComplementarityPairs_left hx hp a b).mp
      (clarke_of_regular hn)
    rw [mem_regularNormalConeAt_socComplementarityPairs_iff (complementary_zero hx.ge)] at hn
    simp only [mem_posTangentConeAt_socComplementaritySet_left hx hp,
      mem_posTangentConeAt_soc_boundary hx hp, real_inner_smul_left] at hn
    have hu : ⟪socReflect x, socUnit E⟫ = x.fst := by simp [socReflect, socUnit]
    have hτ := hn (socUnit E) 0 (.inl ⟨hu.symm ▸ hp.le, rfl⟩)
    rw [hu, inner_zero_right, add_zero] at hτ
    refine ⟨⟨-τ, neg_nonneg.mpr (nonpos_of_mul_nonpos_left hτ hp), by rw [neg_neg]⟩, ?_⟩
    simpa using hn 0 (socReflect x) (.inr ⟨inner_zero_right _, 1, zero_le_one, (one_smul _ _).symm⟩)
  · rintro ⟨⟨τ, hτ, rfl⟩, hb⟩
    rw [mem_regularNormalConeAt_socComplementarityPairs_iff (complementary_zero hx.ge)]
    intro d w ht
    rw [real_inner_smul_left]
    rcases (mem_posTangentConeAt_socComplementaritySet_left hx hp d w).mp ht with
      ⟨hd, rfl⟩ | ⟨hd, c, hc, rfl⟩
    · rw [inner_zero_right, add_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hτ)
        ((mem_posTangentConeAt_soc_boundary hx hp d).mp hd)
    · rw [hd, mul_zero, zero_add, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hc hb

theorem mem_regularNormalConeAt_socComplementarityPairs_right {y : V}
    (hy : y.fst = ‖y.snd‖) (hp : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (0, y)) ↔
      (∃ τ : ℝ, 0 ≤ τ ∧ b = -τ • socReflect y) ∧ ⟪a, socReflect y⟫ ≤ 0 := by
  rw [mem_regularNormalConeAt_socComplementarityPairs_swap (complementary_zero hy.ge),
    mem_regularNormalConeAt_socComplementarityPairs_left hy hp]

/-- At two nonzero points the normal annihilates all coupled tangent directions. -/
theorem mem_clarkeNormalConeAt_socComplementarityPairs_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ clarkeNormalConeAt Ω₂ (pair (x, y)) ↔
      ∀ d w : V, ⟪d, y⟫ = 0 → ⟪w, x⟫ = 0 →
        (∃ c : ℝ, x.fst • socReflect w - y.fst • d = c • x) → ⟪a, d⟫ + ⟪b, w⟫ = 0 := by
  rw [mem_clarkeNormalConeAt_socComplementarityPairs_iff hxy]
  simp only [mem_socTangentLineality_both hxy hx hy, and_imp]

/-- Here the entire tangent cone is a subspace, so the same equations suffice. -/
theorem mem_regularNormalConeAt_socComplementarityPairs_both {x y : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (a b : V) :
    pair (a, b) ∈ regularNormalConeAt Ω₂ (pair (x, y)) ↔
      ∀ d w : V, ⟪d, y⟫ = 0 → ⟪w, x⟫ = 0 →
        (∃ c : ℝ, x.fst • socReflect w - y.fst • d = c • x) → ⟪a, d⟫ + ⟪b, w⟫ = 0 := by
  constructor
  · exact fun hn => (mem_clarkeNormalConeAt_socComplementarityPairs_both hxy hx hy a b).mp
      (clarke_of_regular hn)
  · intro hn
    rw [mem_regularNormalConeAt_socComplementarityPairs_iff hxy]
    intro d w ht
    obtain ⟨hd, hw, hc⟩ := (mem_posTangentConeAt_socComplementaritySet_both hxy hx hy d w).mp ht
    exact (hn d w hd hw hc).le

end Optimlib
