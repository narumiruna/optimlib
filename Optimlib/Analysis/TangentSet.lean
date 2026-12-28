/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Seq

/-!
# Tangent sets along positive steps

The base point is fixed. Outer membership requires one sequence of steps tending to zero
from above. Inner membership requires a feasible perturbation for every such sequence.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology NNReal

namespace Optimlib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The inner tangent cone at a fixed base point. -/
def innerTangentConeAt (S : Set F) (x : F) : Set F :=
  {d | ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) →
    ∃ v : ℕ → F, Tendsto v atTop (𝓝 d) ∧ ∀ᶠ i in atTop, x + h i • v i ∈ S}

/-- Outer second-order tangent set at `x` in the direction `d`. The factor `1/2` makes
`p` the acceleration rather than the quadratic coefficient. -/
def secondOrderTangentSet (S : Set F) (x d : F) : Set F :=
  {p | ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
    ∃ v : ℕ → F, Tendsto v atTop (𝓝 p) ∧
      ∀ᶠ i in atTop, x + h i • d + (h i ^ 2 / 2) • v i ∈ S}

/-- Inner second-order tangent set at `x` in the direction `d`. -/
def innerSecondOrderTangentSet (S : Set F) (x d : F) : Set F :=
  {p | ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) →
    ∃ v : ℕ → F, Tendsto v atTop (𝓝 p) ∧
      ∀ᶠ i in atTop, x + h i • d + (h i ^ 2 / 2) • v i ∈ S}

/-- A feasible sequence gives a positive tangent direction even when `x` is not in `S`. -/
theorem mem_posTangentConeAt_of_tendsto {S : Set F} {x d : F} {h : ℕ → ℝ} {v : ℕ → F}
    (hh : Tendsto h atTop (𝓝[>] 0)) (hv : Tendsto v atTop (𝓝 d))
    (hS : ∀ᶠ i in atTop, x + h i • v i ∈ S) : d ∈ posTangentConeAt S x := by
  rw [posTangentConeAt, mem_tangentConeAt_iff_exists_seq]
  obtain ⟨hh₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hh
  refine ⟨fun i => (h i)⁻¹.toNNReal, fun i => h i • v i, ?_, hS, hv.congr' ?_⟩
  · simpa using hh₀.smul hv
  · filter_upwards [hpos] with i hi
    change 0 < h i at hi
    rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr hi.le), inv_smul_smul₀ hi.ne']

/-- A positive tangent direction is a limit of feasible directions along positive steps. -/
theorem mem_posTangentConeAt_iff_exists_tendsto {S : Set F} {x d : F} (hx : x ∈ S) :
    d ∈ posTangentConeAt S x ↔
      ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
        ∃ v : ℕ → F, Tendsto v atTop (𝓝 d) ∧ ∀ᶠ i in atTop, x + h i • v i ∈ S := by
  constructor
  · intro h
    obtain ⟨c, u, hu, hS, hv⟩ := mem_tangentConeAt_iff_exists_seq.mp h
    rcases eq_or_ne d 0 with rfl | hd
    · obtain ⟨h, hh⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
      exact ⟨h, hh, fun _ => 0, tendsto_const_nhds, .of_forall fun _ => by simpa⟩
    simp only [NNReal.smul_def] at hv
    have hne := hv.eventually_ne hd
    have hc : ∀ᶠ i in atTop, 0 < (c i : ℝ) := hne.mono fun i hi =>
      lt_of_le_of_ne (c i).coe_nonneg (left_ne_zero_of_smul hi).symm
    refine ⟨fun i => (c i : ℝ)⁻¹, tendsto_nhdsWithin_iff.mpr ⟨?_,
      hc.mono fun _ hi => inv_pos.mpr hi⟩, _, hv, ?_⟩
    · -- For a nonzero limit direction, the inverse scale is eventually the norm ratio.
      have hratio := hu.norm.div hv.norm (norm_ne_zero_iff.mpr hd)
      rw [norm_zero, zero_div] at hratio
      refine hratio.congr' ?_
      filter_upwards [hne] with i hi
      simp only [Pi.div_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (c i).coe_nonneg]
      exact div_mul_cancel_right₀ (norm_ne_zero_iff.mpr (right_ne_zero_of_smul hi)) _
    · filter_upwards [hc, hS] with i hi hsi
      rwa [inv_smul_smul₀ hi.ne']
  · rintro ⟨h, hh, v, hv, hS⟩
    exact mem_posTangentConeAt_of_tendsto hh hv hS

/-- Inner tangent directions are positive tangent directions. -/
theorem innerTangentConeAt_subset_posTangentConeAt {S : Set F} {x : F} (hx : x ∈ S) :
    innerTangentConeAt S x ⊆ posTangentConeAt S x := by
  intro d hd
  obtain ⟨h, hh⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  exact (mem_posTangentConeAt_iff_exists_tendsto hx).mpr ⟨h, hh, hd h hh⟩

/-- Inner second-order tangent vectors are outer second-order tangent vectors. -/
theorem innerSecondOrderTangentSet_subset_secondOrderTangentSet (S : Set F) (x d : F) :
    innerSecondOrderTangentSet S x d ⊆ secondOrderTangentSet S x d := by
  intro p hp
  obtain ⟨h, hh⟩ := exists_seq_tendsto (𝓝[>] (0 : ℝ))
  exact ⟨h, hh, hp h hh⟩

/-- A feasible second-order perturbation already gives a first-order tangent direction. -/
theorem mem_posTangentConeAt_of_secondOrderTangentSet_nonempty {S : Set F} {x d : F}
    (h : (secondOrderTangentSet S x d).Nonempty) : d ∈ posTangentConeAt S x := by
  obtain ⟨p, t, ht, v, hv, hS⟩ := h
  refine mem_posTangentConeAt_of_tendsto (v := fun i => d + (t i / 2) • v i) ht ?_ ?_
  · have ht₀ := (tendsto_nhdsWithin_iff.mp ht).1
    simpa using (tendsto_const_nhds (x := d)).add ((ht₀.div_const 2).smul hv)
  · filter_upwards [hS] with i hi
    rwa [smul_add, smul_smul, ← mul_div_assoc, ← sq, ← add_assoc]

@[simp] theorem secondOrderTangentSet_empty (x d : F) :
    secondOrderTangentSet ∅ x d = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro p ⟨_, _, _, _, hS⟩
  exact hS.exists.elim fun _ hi => hi

@[simp] theorem innerSecondOrderTangentSet_empty (x d : F) :
    innerSecondOrderTangentSet ∅ x d = ∅ := by
  apply Set.eq_empty_of_subset_empty
  simpa using innerSecondOrderTangentSet_subset_secondOrderTangentSet ∅ x d

section Prod

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/- Only coordinatewise convergence matters here, not the numerical value of the product norm. -/
omit [NormedSpace ℝ F] [NormedSpace ℝ G] in
private theorem exists_prod_tendsto_iff {p : F} {q : G} {P : ℕ → F × G → Prop} :
    (∃ v : ℕ → F × G, Tendsto v atTop (𝓝 (p, q)) ∧ ∀ᶠ i in atTop, P i (v i)) ↔
      ∃ u : ℕ → F, ∃ v : ℕ → G, Tendsto u atTop (𝓝 p) ∧ Tendsto v atTop (𝓝 q) ∧
        ∀ᶠ i in atTop, P i (u i, v i) := by
  constructor
  · rintro ⟨v, hv, hS⟩
    exact ⟨_, _, hv.fst_nhds, hv.snd_nhds, hS⟩
  · rintro ⟨u, v, hu, hv, hS⟩
    exact ⟨_, hu.prodMk_nhds hv, hS⟩

/-- Coordinatewise criterion for the outer second-order tangent set in a product. -/
theorem mem_secondOrderTangentSet_prod_iff {S : Set (F × G)} {x d p : F} {y w q : G} :
    (p, q) ∈ secondOrderTangentSet S (x, y) (d, w) ↔
      ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
        ∃ u : ℕ → F, ∃ v : ℕ → G, Tendsto u atTop (𝓝 p) ∧ Tendsto v atTop (𝓝 q) ∧
          ∀ᶠ i in atTop, (x + h i • d + (h i ^ 2 / 2) • u i,
            y + h i • w + (h i ^ 2 / 2) • v i) ∈ S := by
  exact exists_congr fun h => and_congr_right fun _ =>
    exists_prod_tendsto_iff (P := fun i z =>
      (x, y) + h i • (d, w) + (h i ^ 2 / 2) • z ∈ S)

/-- Coordinatewise criterion for the inner second-order tangent set in a product. -/
theorem mem_innerSecondOrderTangentSet_prod_iff {S : Set (F × G)} {x d p : F} {y w q : G} :
    (p, q) ∈ innerSecondOrderTangentSet S (x, y) (d, w) ↔
      ∀ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) →
        ∃ u : ℕ → F, ∃ v : ℕ → G, Tendsto u atTop (𝓝 p) ∧ Tendsto v atTop (𝓝 q) ∧
          ∀ᶠ i in atTop, (x + h i • d + (h i ^ 2 / 2) • u i,
            y + h i • w + (h i ^ 2 / 2) • v i) ∈ S := by
  exact forall_congr' fun h => forall_congr' fun _ =>
    exists_prod_tendsto_iff (P := fun i z =>
      (x, y) + h i • (d, w) + (h i ^ 2 / 2) • z ∈ S)

end Prod

section Negation

open Set
open scoped Pointwise

variable {F : Type*} [NormedAddCommGroup F]

theorem interior_neg_set (s : Set F) : interior (-s) = -interior s :=
  ((Homeomorph.neg F).preimage_interior s).symm

theorem frontier_neg_set (s : Set F) : frontier (-s) = -frontier s :=
  ((Homeomorph.neg F).preimage_frontier s).symm

/-- Negating both the base point and the direction preserves positive steps. -/
theorem posTangentConeAt_neg [NormedSpace ℝ F] (s : Set F) (x : F) :
    posTangentConeAt (-s) x = -posTangentConeAt s (-x) := by
  ext d
  rw [Set.mem_neg, posTangentConeAt, posTangentConeAt, mem_tangentConeAt_iff_exists_seq,
    mem_tangentConeAt_iff_exists_seq]
  constructor
  · rintro ⟨c, v, hv, hs, hd⟩
    refine ⟨c, fun i => -v i, by simpa using hv.neg, ?_, ?_⟩
    · simpa only [Set.mem_neg, neg_add] using hs
    · simpa only [smul_neg] using hd.neg
  · rintro ⟨c, v, hv, hs, hd⟩
    refine ⟨c, fun i => -v i, by simpa using hv.neg, ?_, ?_⟩
    · simpa only [Set.mem_neg, neg_add, neg_neg] using hs
    · simpa only [smul_neg, neg_neg] using hd.neg

/-- Negate the position, velocity and acceleration together to pass to the negative set. -/
theorem secondOrderTangentSet_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Set F) (x d : F) :
    secondOrderTangentSet (-s) x d = -secondOrderTangentSet s (-x) (-d) := by
  ext p
  rw [Set.mem_neg]
  constructor
  · rintro ⟨h, hh, v, hv, hs⟩
    refine ⟨h, hh, fun i => -v i, hv.neg, ?_⟩
    simpa only [Set.mem_neg, neg_add, smul_neg] using hs
  · rintro ⟨h, hh, v, hv, hs⟩
    refine ⟨h, hh, fun i => -v i, by simpa using hv.neg, ?_⟩
    simpa only [Set.mem_neg, neg_add, smul_neg, neg_neg] using hs

end Negation

end Optimlib
