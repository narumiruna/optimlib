/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Extrema
public import Optimlib.Problem.Basic

public section

namespace Optimlib

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ} {S : Set E}

/-- Pull back the epigraph by a pair of affine maps. A constant bound gives a sublevel set. -/
theorem convex_affine_sublevel {X : Type*} [AddCommGroup X] [Module ℝ X]
    (hf : ConvexOn ℝ S f) (A : X →ᵃ[ℝ] E) (b : X →ᵃ[ℝ] ℝ) :
    Convex ℝ {x | A x ∈ S ∧ f (A x) ≤ b x} :=
  hf.convex_epigraph.affine_preimage (A.prod b)

theorem convex_minimizers (hf : ConvexOn ℝ S f) : Convex ℝ (minimizers f S) := by
  intro x hx y hy a b ha hb hab
  rw [mem_minimizers_iff] at hx hy ⊢
  refine ⟨hf.1 hx.1 hy.1 ha hb hab, fun z hz => ?_⟩
  exact (hf.convex_le (f z) ⟨hx.1, hx.2 hz⟩ ⟨hy.1, hy.2 hz⟩ ha hb hab).2

/-- Strict convexity gives uniqueness if a minimizer exists. -/
theorem minimizers_subsingleton (hf : StrictConvexOn ℝ S f) : (minimizers f S).Subsingleton := by
  intro x hx y hy
  rw [mem_minimizers_iff] at hx hy
  exact hf.eq_of_isMinOn hx.2 hy.2 hx.1 hy.1

variable [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

theorem localMinimizers_eq_minimizers (hf : ConvexOn ℝ S f) :
    localMinimizers f S = minimizers f S := by
  refine Set.Subset.antisymm ?_ (minimizers_subset_localMinimizers f S)
  intro x hx
  rw [mem_localMinimizers_iff] at hx
  exact mem_minimizers_iff.mpr ⟨hx.1, IsMinOn.of_isLocalMinOn_of_convexOn hx.1 hx.2 hf⟩

end Optimlib
