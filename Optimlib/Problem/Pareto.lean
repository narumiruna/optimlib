/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Function
public import Optimlib.Problem.Basic

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Pareto minimizers and weighted sums

The objectives are ordered componentwise. For finitely many objectives, separation of
the lower orthant from the convex upper image characterizes weak Pareto minimizers.
Neither closedness of the upper image nor a vector space structure on the decision
space is required for this characterization.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

variable {X ι : Type*} {F : X → ι → ℝ} {S : Set X} {x : X}

/-- No feasible point improves one objective without worsening another.
The strict product order requires at least one strict inequality. -/
def paretoMinimizers (F : X → ι → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, ¬ F y < F x}

/-- No feasible point strictly improves every objective. -/
def weakParetoMinimizers (F : X → ι → ℝ) (S : Set X) : Set X :=
  {x | x ∈ S ∧ ∀ y ∈ S, ¬ ∀ i, F y i < F x i}

theorem paretoMinimizers_subset_weakParetoMinimizers [Nonempty ι] (F : X → ι → ℝ) (S : Set X) :
    paretoMinimizers F S ⊆ weakParetoMinimizers F S := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact fun _ hx => ⟨hx.1, fun y hy h => hx.2 y hy
    (Pi.lt_def.mpr ⟨fun j => (h j).le, i, h i⟩)⟩

/-- All componentwise upper bounds on attainable objective vectors. -/
def paretoUpperImage (F : X → ι → ℝ) (S : Set X) : Set (ι → ℝ) :=
  {z | ∃ x ∈ S, F x ≤ z}

/-- Componentwise convexity on a convex feasible set suffices for a convex upper image. -/
theorem convex_paretoUpperImage [AddCommMonoid X] [Module ℝ X] (hF : ConvexOn ℝ S F) :
    Convex ℝ (paretoUpperImage F S) := by
  rintro p ⟨x, hx, hxp⟩ q ⟨y, hy, hyq⟩ a b ha hb hab
  exact ⟨_, hF.1 hx hy ha hb hab, (hF.2 hx hy ha hb hab).trans
    (add_le_add (smul_le_smul_of_nonneg_left hxp ha) (smul_le_smul_of_nonneg_left hyq hb))⟩

variable [Fintype ι] {w : ι → ℝ}

/-- Scalar objective obtained by assigning weight `w i` to objective `i`. -/
noncomputable def weightedObjective (F : X → ι → ℝ) (w : ι → ℝ) (x : X) : ℝ :=
  ∑ i, w i * F x i

/-- Strictly positive weights detect even a single strict improvement. -/
theorem mem_paretoMinimizers_of_weightedObjective (hw : ∀ i, 0 < w i)
    (hx : x ∈ minimizers (weightedObjective F w) S) : x ∈ paretoMinimizers F S := by
  refine ⟨hx.1, fun y hy h => (hx.2 hy).not_gt ?_⟩
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.mp h
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (hle j) (hw j).le)
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left hi (hw i)⟩

/-- Nonnegative weights, not all zero, detect a simultaneous strict improvement. -/
theorem mem_weakParetoMinimizers_of_weightedObjective (hw : 0 ≤ w) (hne : w ≠ 0)
    (hx : x ∈ minimizers (weightedObjective F w) S) : x ∈ weakParetoMinimizers F S := by
  refine ⟨hx.1, fun y hy h => (hx.2 hy).not_gt ?_⟩
  obtain ⟨_, i, hi⟩ := Pi.lt_def.mp (lt_of_le_of_ne hw hne.symm)
  exact Finset.sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw j))
    ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left (h i) hi⟩

/-- A weak Pareto minimizer of a problem with convex upper image is supported by a
nonzero nonnegative weighting. The separating functional supplies the weights. -/
theorem exists_weightedObjective_of_mem_weakParetoMinimizers
    (hc : Convex ℝ (paretoUpperImage F S)) (hx : x ∈ weakParetoMinimizers F S) :
    ∃ w : ι → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ x ∈ minimizers (weightedObjective F w) S := by
  classical
  have hint : interior (Set.Iic (F x)) = {z | ∀ i, z i < F x i} := by
    rw [← Set.pi_univ_Iic, interior_pi_set Set.finite_univ]
    ext z
    simp only [Set.mem_univ_pi, interior_Iic, Set.mem_Iio, Set.mem_ofPred_eq]
  have hdis : Disjoint (interior (Set.Iic (F x))) (paretoUpperImage F S) := by
    rw [hint, Set.disjoint_left]
    rintro z hz ⟨y, hy, hle⟩
    exact hx.2 y hy fun i => (hle i).trans_lt (hz i)
  have hne : (interior (Set.Iic (F x))).Nonempty := by
    rw [hint]
    exact ⟨fun i => F x i - 1, fun i => sub_lt_self _ zero_lt_one⟩
  obtain ⟨L, c, hL, hlo, hhi⟩ := geometric_hahn_banach_of_nonempty_interior
    (convex_Iic _) hc hdis hne ⟨F x, x, hx.1, le_rfl⟩
  have hmin (z) (hz : z ∈ paretoUpperImage F S) : L (F x) ≤ L z :=
    (hlo _ Set.self_mem_Iic).trans (hhi z hz)
  let w : ι → ℝ := fun i => L (Pi.single i 1)
  have hrepr (z : ι → ℝ) : L z = ∑ i, w i * z i := by
    calc
      L z = L (∑ i, Pi.single i (z i)) := by rw [Finset.univ_sum_single]
      _ = ∑ i, w i * z i := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        simpa [w, ← Pi.single_smul, mul_comm] using L.map_smul (z i) (Pi.single i 1)
  refine ⟨w, ?_, ?_, hx.1, fun y hy => ?_⟩
  · intro i
    have h := hmin (F x + Pi.single i 1)
      ⟨x, hx.1, le_add_of_nonneg_right (Pi.single_nonneg.mpr zero_le_one)⟩
    rwa [map_add, le_add_iff_nonneg_right] at h
  · intro hw
    apply hL
    exact ContinuousLinearMap.ext fun z => by simp [hrepr, hw]
  · change weightedObjective F w x ≤ weightedObjective F w y
    simpa only [hrepr, weightedObjective] using hmin (F y) ⟨y, hy, le_rfl⟩

/-- For a convex upper image, scalarization recovers exactly the weak Pareto minimizers. -/
theorem mem_weakParetoMinimizers_iff_weightedObjective (hc : Convex ℝ (paretoUpperImage F S)) :
    x ∈ weakParetoMinimizers F S ↔
      ∃ w : ι → ℝ, 0 ≤ w ∧ w ≠ 0 ∧ x ∈ minimizers (weightedObjective F w) S := by
  refine ⟨exists_weightedObjective_of_mem_weakParetoMinimizers hc, ?_⟩
  rintro ⟨_, hw, hne, hx⟩
  exact mem_weakParetoMinimizers_of_weightedObjective hw hne hx

end Optimlib
