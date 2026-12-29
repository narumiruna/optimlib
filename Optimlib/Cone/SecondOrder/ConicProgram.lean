/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Product
public import Optimlib.Cone.SecondOrder.Complementarity
public import Optimlib.Problem.ConicProgram

/-!
# Second-order cone programs

A complementary pair in each block certifies optimality for a standard-form SOCP.
For the norm epigraph the equality map fixes the vector coordinate, so the dual
feasible set is the closed unit ball. Rotated quadratic constraints use the same SOC.
-/

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

section Certificates

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {b y : Y}

section Single

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {A : WithLp 2 (ℝ × E) →L[ℝ] Y}
  {c x : WithLp 2 (ℝ × E)}

/-- The dual slack of an SOCP satisfies the same norm inequality as the primal point. -/
theorem mem_conicDualFeasible_soc :
    y ∈ conicDualFeasible (secondOrderCone E) A c ↔
      c - A.adjoint y ∈ secondOrderCone E := by
  rw [conicDualFeasible, Set.mem_ofPred, innerDual_secondOrderCone]

/-- One complementary SOC pair certifies a primal minimum and a dual maximum. -/
theorem socp_optimal_of_complementary (hx : A x = b)
    (h : (x, c - A.adjoint y) ∈ socComplementaritySet E) :
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible (secondOrderCone E) A b) ∧
      y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible (secondOrderCone E) A c) := by
  apply conic_optimal_of_complementary ⟨hx, h.1⟩ (mem_conicDualFeasible_soc.mpr h.2.1)
  rw [real_inner_comm]
  exact h.2.2

end Single

section Blocks

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
local notation "K" => productCone (fun i => secondOrderCone (E i))
variable {A : PiLp 2 (fun i => WithLp 2 (ℝ × E i)) →L[ℝ] Y}
  {c x : PiLp 2 (fun i => WithLp 2 (ℝ × E i))}

/-- Each block of the dual slack must lie in its own SOC. -/
theorem mem_conicDualFeasible_socBlocks :
    y ∈ conicDualFeasible K A c ↔ ∀ i, (c - A.adjoint y) i ∈ secondOrderCone (E i) := by
  simp only [conicDualFeasible, Set.mem_ofPred, innerDual_productCone, mem_productCone,
    innerDual_secondOrderCone]

/-- Blockwise complementarity suffices even when the equality map couples the blocks. -/
theorem socpBlocks_optimal_of_complementary (hx : A x = b)
    (h : ∀ i, (x i, (c - A.adjoint y) i) ∈ socComplementaritySet (E i)) :
    x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b) ∧
      y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible K A c) := by
  apply conic_optimal_of_complementary
    ⟨hx, (mem_productCone _ _).mpr fun i => (h i).1⟩
    (mem_conicDualFeasible_socBlocks.mpr fun i => (h i).2.1)
  rw [real_inner_comm, PiLp.inner_apply]
  exact Finset.sum_eq_zero fun i _ => (h i).2.2

end Blocks

end Certificates

section NormEpigraph

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "P" => WithLp.sndL 2 ℝ ℝ E
local notation "e" => WithLp.toLp 2 ((1 : ℝ), (0 : E))

/-- Fixing the vector coordinate and minimizing the scalar gives a unit ball dual. -/
theorem mem_socNorm_dualFeasible (y : E) :
    y ∈ conicDualFeasible (secondOrderCone E) P e ↔ ‖y‖ ≤ 1 := by
  have h : (P).adjoint y = WithLp.toLp 2 ((0 : ℝ), y) := by
    apply ext_inner_left ℝ
    intro z
    simp [ContinuousLinearMap.adjoint_inner_right, WithLp.prod_inner_apply]
  rw [mem_conicDualFeasible_soc, h]
  simp

omit [CompleteSpace E] in
private theorem socNorm_dual_certificate (a : E) :
    ‖normalize a‖ ≤ 1 ∧ ⟪a, normalize a⟫ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  refine ⟨(norm_normalize ha).le, ?_⟩
  calc
    ⟪a, normalize a⟫ = ⟪‖a‖ • normalize a, normalize a⟫ := by rw [norm_smul_normalize]
    _ = ‖a‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalize ha,
      one_pow, mul_one]

/-- For `min t` subject to `(t, a) ∈ K`, the primal optimum is `(‖a‖, a)` and
the dual optimum is the normalized vector, or zero when `a = 0`. -/
theorem socNorm_optimal (a : E) :
    WithLp.toLp 2 (‖a‖, a) ∈ minimizers (fun z => ⟪e, z⟫)
        (conicFeasible (secondOrderCone E) P a) ∧
      normalize a ∈ minimizers (fun y => -⟪a, y⟫) (conicDualFeasible (secondOrderCone E) P e) := by
  obtain ⟨hy, heq⟩ := socNorm_dual_certificate a
  apply conic_optimal_of_eq ⟨rfl, by simp⟩ ((mem_socNorm_dualFeasible _).mpr hy)
  simp [WithLp.prod_inner_apply, heq]

/-- Eliminate the fixed coordinate on the primal side and the slack on the dual side. -/
theorem socNorm_scalar_optimal (a : E) :
    ‖a‖ ∈ minimizers id {t : ℝ | WithLp.toLp 2 (t, a) ∈ secondOrderCone E} ∧
      normalize a ∈ minimizers (fun y => -⟪a, y⟫) {y : E | ‖y‖ ≤ 1} := by
  obtain ⟨hx, hy⟩ := socNorm_optimal a
  have hdual : conicDualFeasible (secondOrderCone E) P e = {y : E | ‖y‖ ≤ 1} :=
    Set.ext mem_socNorm_dualFeasible
  rw [hdual] at hy
  refine ⟨⟨hx.1.2, ?_⟩, hy⟩
  intro t ht
  simpa [WithLp.prod_inner_apply] using
    isMinOn_iff.mp hx.2 (WithLp.toLp 2 (t, a)) ⟨rfl, ht⟩

/-- Both optimal values are the norm. Negate the infimum for the dual maximization. -/
theorem socNorm_optimalValue (a : E) :
    optimalValue (fun z => ⟪e, z⟫) (conicFeasible (secondOrderCone E) P a) = ‖a‖ ∧
      -optimalValue (fun y => -⟪a, y⟫) (conicDualFeasible (secondOrderCone E) P e) = ‖a‖ := by
  obtain ⟨hx, hy⟩ := socNorm_optimal a
  rw [(mem_minimizers_iff_optimalValue.mp hx).2, (mem_minimizers_iff_optimalValue.mp hy).2]
  simp [WithLp.prod_inner_apply, (socNorm_dual_certificate a).2]

end NormEpigraph

section Rotated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A rotated cone constraint as an ordinary SOC constraint. The signs of both
scalar factors follow from the SOC inequality, even if one factor vanishes. -/
theorem rotated_norm_sq_iff_mem_secondOrderCone (x : E) (s t : ℝ) :
    0 ≤ s ∧ 0 ≤ t ∧ ‖x‖ ^ 2 ≤ s * t ↔
      WithLp.toLp 2 (s + t, WithLp.toLp 2 (s - t, (2 : ℝ) • x)) ∈
        secondOrderCone (WithLp 2 (ℝ × E)) := by
  let z := WithLp.toLp 2 (s - t, (2 : ℝ) • x)
  rw [mem_secondOrderCone]
  change _ ↔ ‖z‖ ≤ s + t
  have hz : ‖z‖ ^ 2 = (s - t) ^ 2 + (2 * ‖x‖) ^ 2 := by
    norm_num [WithLp.prod_norm_sq_eq_of_L2, z, norm_smul, Real.norm_eq_abs, sq_abs]
  constructor
  · rintro ⟨hs, ht, hx⟩
    rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg hs ht), hz]
    linarith
  · intro h
    have hab : |s - t| ≤ s + t := by
      rw [← Real.norm_eq_abs]
      exact (WithLp.norm_fst_le ℝ z).trans h
    obtain ⟨hl, hu⟩ := abs_le.mp hab
    have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h
    exact ⟨by linarith, by linarith, by linarith⟩

/-- A squared norm epigraph needs no separate sign restriction on the bound. -/
theorem norm_sq_le_iff_mem_secondOrderCone (x : E) (t : ℝ) :
    ‖x‖ ^ 2 ≤ t ↔
      WithLp.toLp 2 (t + 1, WithLp.toLp 2 (t - 1, (2 : ℝ) • x)) ∈
        secondOrderCone (WithLp 2 (ℝ × E)) := by
  rw [← rotated_norm_sq_iff_mem_secondOrderCone, mul_one]
  exact ⟨fun h => ⟨(sq_nonneg _).trans h, zero_le_one, h⟩, fun h => h.2.2⟩

end Rotated

end Optimlib
