module

public import Optimlib.Problem.HomogeneousEmbedding
public import Optimlib.Problem.LinearProgram
import Optimlib.Algorithm.SimplexPhaseI

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y]
  [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

theorem exists_homogeneousSolution_lp (A : X →L[ℝ] Y) (b : Y) (c : X) :
    ∃ x y τ, IsHomogeneousSolution (nonnegOrthant ι) A b c x y τ ∧
      0 < τ + (⟪b, y⟫ - ⟪c, x⟫) := by
  let e := Fintype.equivFin ι
  let order := LinearOrder.lift' e e.injective
  rcases LPBasis.two_phase_range A b c with hi | ⟨hb, _, C, _, _, _, hr | ho⟩
  · have hn : ¬ ∃ x, 0 ≤ x ∧ A x = b := by
      rintro ⟨x, hx, he⟩
      exact Set.notMem_empty x (hi ▸ (mem_lpFeasible_iff.mpr ⟨he, hx⟩ : x ∈ lpFeasible A b))
    rw [farkas_iff] at hn
    push Not at hn
    obtain ⟨v, hv, hneg⟩ := hn
    refine ⟨0, -v, 0, ?_⟩
    rw [zero_add, isHomogeneousSolution_primal_certificate_iff, map_neg, neg_neg,
      innerDual_nonnegOrthant, mem_nonnegOrthant, inner_neg_right]
    exact ⟨hv, neg_pos.mpr hneg⟩
  · obtain ⟨⟨j, hj, _, hd⟩, _⟩ := hr
    refine ⟨C.direction j, 0, 0, ?_⟩
    rw [zero_add, isHomogeneousSolution_dual_certificate_iff, mem_nonnegOrthant, C.cost_direction]
    exact ⟨hd, congrArg Subtype.val (C.map_direction j), hj⟩
  · obtain ⟨hx, y, hy, he⟩ := ho
    refine ⟨C.solve ⟨b, hb⟩, y, 1, isHomogeneousSolution_one_iff.mpr ⟨?_, ?_, he⟩, ?_⟩
    · rw [conicFeasible_nonnegOrthant]
      exact hx.1
    · rwa [conicDualFeasible_nonnegOrthant]
    · rw [he, sub_self, add_zero]
      exact one_pos

end Optimlib
