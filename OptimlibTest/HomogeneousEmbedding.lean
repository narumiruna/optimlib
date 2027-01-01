import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.HomogeneousEmbedding

local notation "K" => ProperCone.nonneg ℝ ℝ
local notation "D" => ProperCone.innerDual (K : Set ℝ)
local notation "A" => ContinuousLinearMap.id ℝ ℝ
local notation "Z" => (0 : ℝ →L[ℝ] ℝ)

private theorem mem_dual {r : ℝ} : r ∈ D ↔ 0 ≤ r := by
  rw [ProperCone.mem_innerDual]
  constructor
  · intro hr
    simpa [Real.inner_apply] using hr (x := 1) (ProperCone.mem_nonneg.mpr zero_le_one)
  · intro hr x hx
    rw [Real.inner_apply]
    exact mul_nonneg hx hr

theorem scaled : IsHomogeneousSolution K A 3 (-2) 6 (-4) 2 := by
  have hx : (3 : ℝ) ∈ conicFeasible K A 3 := ⟨rfl, ProperCone.mem_nonneg.mpr (by norm_num)⟩
  have hy : (-2 : ℝ) ∈ conicDualFeasible K A (-2) := by simp [conicDualFeasible]
  convert isHomogeneousSolution_of_eq hx hy (by norm_num [Real.inner_apply])
    (by norm_num : (0 : ℝ) < 2) using 1 <;> norm_num [smul_eq_mul]

theorem normalized_optimal :
    (3 : ℝ) ∈ minimizers (fun z => ⟪(-2 : ℝ), z⟫) (conicFeasible K A 3) ∧
    (-2 : ℝ) ∈ minimizers (fun w => -⟪(3 : ℝ), w⟫) (conicDualFeasible K A (-2)) := by
  have h := scaled.optimal (by norm_num)
  norm_num [smul_eq_mul] at h ⊢
  exact h

theorem wrong_sign_or_scale :
    (2 : ℝ) • (-2 : ℝ) + (A).adjoint (-4) ∉ D ∧ (6 : ℝ) ∉ conicFeasible K A 3 ∧
    (-4 : ℝ) ∉ minimizers (fun w => -⟪(3 : ℝ), w⟫) (conicDualFeasible K A (-2)) := by
  refine ⟨?_, ?_, fun h => ?_⟩
  · rw [mem_dual]
    norm_num [smul_eq_mul]
  · norm_num [conicFeasible]
  · have he := eq_of_mem_minimizers normalized_optimal.2 h
    norm_num [Real.inner_apply] at he

theorem zero_inconclusive :
    IsHomogeneousSolution K A 3 (-2) 0 0 0 ∧
    (conicFeasible K A 3).Nonempty ∧ (conicDualFeasible K A (-2)).Nonempty :=
  ⟨isHomogeneousSolution_zero _ _ _ _, ⟨_, normalized_optimal.1.1⟩, ⟨_, normalized_optimal.2.1⟩⟩

theorem zero_scalars_primal_certificate :
    IsHomogeneousSolution K Z 1 1 1 1 0 ∧
      ⟪(1 : ℝ), (1 : ℝ)⟫ - ⟪(1 : ℝ), (1 : ℝ)⟫ = 0 ∧
      -(Z).adjoint 1 = 0 ∧ ⟪(1 : ℝ), (1 : ℝ)⟫ = 1 ∧
      (Z).adjoint (-1) ∈ D ∧ ⟪(1 : ℝ), (-1 : ℝ)⟫ < 0 ∧ conicFeasible K Z 1 = ∅ := by
  norm_num [IsHomogeneousSolution, Real.inner_apply, ProperCone.mem_nonneg, conicFeasible]

theorem infeasible :
    IsHomogeneousSolution K A (-1) 1 0 (-1) 0 ∧ (A).adjoint (-1) ∉ D ∧
      conicFeasible K A (-1) = ∅ := by
  have h : IsHomogeneousSolution K A (-1) 1 0 (-1) 0 ∧
      0 < ⟪(-1 : ℝ), (-1 : ℝ)⟫ - ⟪(1 : ℝ), (0 : ℝ)⟫ := by
    rw [isHomogeneousSolution_primal_certificate_iff, mem_dual]
    norm_num [Real.inner_apply]
  refine ⟨h.1, ?_, h.1.primal_infeasible h.2 (by norm_num [Real.inner_apply])⟩
  rw [mem_dual]
  norm_num

theorem unbounded :
    IsHomogeneousSolution K Z 0 (-1) 1 0 0 ∧ conicDualFeasible K Z (-1) = ∅ ∧
      optimalValue (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible K Z 0) = ⊥ := by
  have hn : ⟪(-1 : ℝ), (1 : ℝ)⟫ < 0 := by norm_num [Real.inner_apply]
  have h : IsHomogeneousSolution K Z 0 (-1) 1 0 0 ∧
      0 < ⟪(0 : ℝ), (0 : ℝ)⟫ - ⟪(-1 : ℝ), (1 : ℝ)⟫ :=
    isHomogeneousSolution_dual_certificate_iff.mpr ⟨ProperCone.mem_nonneg.mpr zero_le_one, rfl, hn⟩
  exact ⟨h.1, h.1.dual_infeasible h.2 hn, h.1.unbounded h.2 hn ⟨0, rfl, (K).zero_mem⟩⟩

theorem both_certificates :
    IsHomogeneousSolution K Z 1 (-1) 1 1 0 ∧ conicFeasible K Z 1 = ∅ ∧
      conicDualFeasible K Z (-1) = ∅ ∧
      optimalValue (fun x => ⟪(-1 : ℝ), x⟫) (conicFeasible K Z 1) = ⊤ := by
  have h : IsHomogeneousSolution K Z 1 (-1) 1 1 0 := by
    norm_num [IsHomogeneousSolution, Real.inner_apply, ProperCone.mem_nonneg]
  have hκ : 0 < ⟪(1 : ℝ), (1 : ℝ)⟫ - ⟪(-1 : ℝ), (1 : ℝ)⟫ := by norm_num [Real.inner_apply]
  have hp := h.primal_infeasible hκ (by norm_num [Real.inner_apply])
  exact ⟨h, hp, h.dual_infeasible hκ (by norm_num [Real.inner_apply]), by rw [hp, optimalValue_empty]⟩

local notation "F" => supportFace K 1
local notation "j" => Submodule.subtypeL (coneSpan F)

theorem incompatible_reduced_multiplier :
    IsHomogeneousSolution (spanCone F) ((A).comp j) 0 ((j).adjoint 0) 0 1 1 ∧
    (0 : ℝ) ∈ minimizers (fun z => ⟪(0 : ℝ), z⟫) (conicFeasible K A 0) ∧
    (1 : ℝ) ∉ minimizers (fun w => -⟪(0 : ℝ), w⟫) (conicDualFeasible K A 0) := by
  have cert : FacialCertificate K A 0 1 := by
    refine ⟨by simp, inner_zero_left _, 1, ProperCone.mem_nonneg.mpr zero_le_one, ?_⟩
    simp
  have hc : FacialChain A 0 K [1] F :=
    .cons cert (by rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]; exact .nil _)
  have h : IsHomogeneousSolution (spanCone F) ((A).comp j) 0 ((j).adjoint 0) 0 1 1 := by
    refine isHomogeneousSolution_one_iff.mpr ⟨⟨map_zero _, (spanCone F).zero_mem⟩,
      mem_reduced_dual_iff.mpr ?_, by simp⟩
    refine ProperCone.mem_innerDual.mpr fun z hz => ?_
    have hz0 : z = 0 := by simpa [Real.inner_apply] using (mem_supportFace.mp hz).2
    simp [hz0]
  refine ⟨h, ?_, ?_⟩
  · simpa using hc.primal_optimal_of_homogeneous h one_pos
  · have he := hc.dual_optimal_of_homogeneous_iff h one_pos
    rw [inv_one, one_smul, mem_dual] at he
    rw [he]
    norm_num

local notation "U" => EuclideanSpace ℝ (Fin 1)
local notation "P" => EuclideanSpace ℝ (Fin 2)

theorem dependent_rows :
    let B : U →L[ℝ] P := (EuclideanSpace.proj (0 : Fin 1)).smulRight (!₂[1, 2] : P)
    let b := (!₂[3, 6] : P)
    let c := (!₂[1] : U)
    ¬ Function.Surjective B ∧ ∃ x y τ, IsHomogeneousSolution (nonnegOrthant (Fin 1)) B b c x y τ ∧
      0 < τ + (⟪b, y⟫ - ⟪c, x⟫) := by
  intro B b c
  refine ⟨fun hs => ?_, exists_homogeneousSolution_lp B b c⟩
  obtain ⟨z, hz⟩ := hs !₂[0, 1]
  have h0 := congrArg (fun w : P => w 0) hz
  have h1 := congrArg (fun w : P => w 1) hz
  norm_num [B] at h0 h1
  linarith

end Optimlib.Examples.HomogeneousEmbedding

#print axioms Optimlib.IsHomogeneousSolution
#print axioms Optimlib.IsHomogeneousSolution.complementary
#print axioms Optimlib.isHomogeneousSolution_zero
#print axioms Optimlib.IsHomogeneousSolution.normalized
#print axioms Optimlib.IsHomogeneousSolution.optimal
#print axioms Optimlib.isHomogeneousSolution_of_eq
#print axioms Optimlib.isHomogeneousSolution_one_iff
#print axioms Optimlib.IsHomogeneousSolution.of_kappa_pos
#print axioms Optimlib.IsHomogeneousSolution.certificates
#print axioms Optimlib.IsHomogeneousSolution.primal_infeasible
#print axioms Optimlib.IsHomogeneousSolution.dual_infeasible
#print axioms Optimlib.IsHomogeneousSolution.infeasible
#print axioms Optimlib.IsHomogeneousSolution.unbounded
#print axioms Optimlib.isHomogeneousSolution_primal_certificate_iff
#print axioms Optimlib.isHomogeneousSolution_dual_certificate_iff
#print axioms Optimlib.FacialChain.primal_optimal_of_homogeneous
#print axioms Optimlib.FacialChain.dual_optimal_of_homogeneous_iff
#print axioms Optimlib.exists_homogeneousSolution_lp
#print axioms Optimlib.Examples.HomogeneousEmbedding.scaled
#print axioms Optimlib.Examples.HomogeneousEmbedding.normalized_optimal
#print axioms Optimlib.Examples.HomogeneousEmbedding.wrong_sign_or_scale
#print axioms Optimlib.Examples.HomogeneousEmbedding.zero_inconclusive
#print axioms Optimlib.Examples.HomogeneousEmbedding.zero_scalars_primal_certificate
#print axioms Optimlib.Examples.HomogeneousEmbedding.infeasible
#print axioms Optimlib.Examples.HomogeneousEmbedding.unbounded
#print axioms Optimlib.Examples.HomogeneousEmbedding.both_certificates
#print axioms Optimlib.Examples.HomogeneousEmbedding.incompatible_reduced_multiplier
#print axioms Optimlib.Examples.HomogeneousEmbedding.dependent_rows
