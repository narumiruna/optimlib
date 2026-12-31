module

public import Optimlib.Problem.ConicProgram
public import Optimlib.Duality.ReducedConic
import Optimlib.Problem.IntegerHull

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

section Certificates

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]

def IsHomogeneousSolution (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c x : X) (y : Y) (τ : ℝ) : Prop :=
  x ∈ K ∧ 0 ≤ τ ∧ τ • c - A.adjoint y ∈ ProperCone.innerDual (K : Set X) ∧
    A x = τ • b ∧ 0 ≤ ⟪b, y⟫ - ⟪c, x⟫

variable {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b y : Y} {c x : X} {τ : ℝ}

theorem IsHomogeneousSolution.complementary (h : IsHomogeneousSolution K A b c x y τ) :
    ⟪x, τ • c - A.adjoint y⟫ = 0 ∧ τ * (⟪b, y⟫ - ⟪c, x⟫) = 0 := by
  have h₁ := ProperCone.mem_innerDual.mp h.2.2.1 h.1
  have h₂ := mul_nonneg h.2.1 h.2.2.2.2
  have h₃ : ⟪x, τ • c - A.adjoint y⟫ = -(τ * (⟪b, y⟫ - ⟪c, x⟫)) := by
    rw [inner_sub_right, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
      h.2.2.2.1, real_inner_smul_left, real_inner_comm x c, mul_sub, neg_sub]
  constructor <;> linarith only [h₁, h₂, h₃]

theorem isHomogeneousSolution_zero (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) :
    IsHomogeneousSolution K A b c 0 0 0 := by
  simp [IsHomogeneousSolution]

theorem IsHomogeneousSolution.normalized (h : IsHomogeneousSolution K A b c x y τ)
    (hτ : 0 < τ) :
    τ⁻¹ • x ∈ conicFeasible K A b ∧ τ⁻¹ • y ∈ conicDualFeasible K A c ∧
      ⟪c, τ⁻¹ • x⟫ = ⟪b, τ⁻¹ • y⟫ := by
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h.complementary.2).resolve_left hτ.ne')
  refine ⟨⟨?_, K.smul_mem h.1 (inv_pos.mpr hτ).le⟩, ?_, ?_⟩
  · rw [map_smul, h.2.2.2.1, inv_smul_smul₀ hτ.ne']
  · change c - A.adjoint (τ⁻¹ • y) ∈ ProperCone.innerDual (K : Set X)
    have hs := (ProperCone.innerDual (K : Set X)).smul_mem h.2.2.1 (inv_pos.mpr hτ).le
    rwa [smul_sub, inv_smul_smul₀ hτ.ne', ← map_smul] at hs
  · rw [real_inner_smul_right, real_inner_smul_right, he]

theorem IsHomogeneousSolution.optimal (h : IsHomogeneousSolution K A b c x y τ) (hτ : 0 < τ) :
    τ⁻¹ • x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b) ∧
      τ⁻¹ • y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible K A c) := by
  obtain ⟨hx, hy, he⟩ := h.normalized hτ
  exact conic_optimal_of_eq hx hy he

theorem isHomogeneousSolution_of_eq (hx : x ∈ conicFeasible K A b)
    (hy : y ∈ conicDualFeasible K A c) (he : ⟪c, x⟫ = ⟪b, y⟫) (hτ : 0 < τ) :
    IsHomogeneousSolution K A b c (τ • x) (τ • y) τ := by
  refine ⟨K.smul_mem hx.2 hτ.le, hτ.le, ?_, ?_, ?_⟩
  · rw [map_smul, ← smul_sub]
    exact (ProperCone.innerDual (K : Set X)).smul_mem hy hτ.le
  · rw [map_smul, hx.1]
  · rw [real_inner_smul_right, real_inner_smul_right, he, sub_self]

theorem isHomogeneousSolution_one_iff :
    IsHomogeneousSolution K A b c x y 1 ↔
      x ∈ conicFeasible K A b ∧ y ∈ conicDualFeasible K A c ∧ ⟪c, x⟫ = ⟪b, y⟫ := by
  constructor
  · intro h
    simpa only [inv_one, one_smul] using h.normalized one_pos
  · rintro ⟨hx, hy, he⟩
    simpa only [one_smul] using isHomogeneousSolution_of_eq hx hy he one_pos

theorem IsHomogeneousSolution.of_kappa_pos (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) :
    τ = 0 ∧ -A.adjoint y ∈ ProperCone.innerDual (K : Set X) ∧ A x = 0 := by
  have ht := (mul_eq_zero.mp h.complementary.2).resolve_right hκ.ne'
  exact ⟨ht, by simpa only [ht, zero_smul, zero_sub] using h.2.2.1,
    by simpa only [ht, zero_smul] using h.2.2.2.1⟩

theorem IsHomogeneousSolution.certificates (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) :
    τ = 0 ∧ ((-A.adjoint y ∈ ProperCone.innerDual (K : Set X) ∧ 0 < ⟪b, y⟫) ∨
      (x ∈ K ∧ A x = 0 ∧ ⟪c, x⟫ < 0)) := by
  obtain ⟨ht, hy, hx⟩ := h.of_kappa_pos hκ
  refine ⟨ht, ?_⟩
  rcases lt_or_ge 0 ⟪b, y⟫ with hp | hn
  · exact .inl ⟨hy, hp⟩
  · exact .inr ⟨h.1, hx, (sub_pos.mp hκ).trans_le hn⟩

theorem IsHomogeneousSolution.primal_infeasible (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) (hby : 0 < ⟪b, y⟫) : conicFeasible K A b = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have hn := ProperCone.mem_innerDual.mp (h.of_kappa_pos hκ).2.1 hz.2
  rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hz.1, neg_nonneg] at hn
  exact hby.not_ge hn

theorem IsHomogeneousSolution.dual_infeasible (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) (hcx : ⟪c, x⟫ < 0) : conicDualFeasible K A c = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun w hw => ?_
  have hn := ProperCone.mem_innerDual.mp hw h.1
  rw [inner_sub_right, ContinuousLinearMap.adjoint_inner_right, (h.of_kappa_pos hκ).2.2,
    inner_zero_left, sub_zero, real_inner_comm] at hn
  exact hcx.not_ge hn

theorem IsHomogeneousSolution.infeasible (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) : conicFeasible K A b = ∅ ∨ conicDualFeasible K A c = ∅ := by
  rcases (h.certificates hκ).2 with ⟨_, hby⟩ | ⟨_, _, hcx⟩
  · exact .inl (h.primal_infeasible hκ hby)
  · exact .inr (h.dual_infeasible hκ hcx)

theorem IsHomogeneousSolution.unbounded (h : IsHomogeneousSolution K A b c x y τ)
    (hκ : 0 < ⟪b, y⟫ - ⟪c, x⟫) (hcx : ⟪c, x⟫ < 0) (hne : (conicFeasible K A b).Nonempty) :
    optimalValue (fun z => ⟪c, z⟫) (conicFeasible K A b) = ⊥ := by
  refine optimalValue_eq_bot_of_recessionCone_neg hne ?_ hcx
  intro z hz t ht
  refine ⟨?_, add_mem hz.2 (K.smul_mem h.1 ht)⟩
  rw [map_add, hz.1, map_smul, (h.of_kappa_pos hκ).2.2, smul_zero, add_zero]

theorem isHomogeneousSolution_primal_certificate_iff :
    IsHomogeneousSolution K A b c 0 y 0 ∧ 0 < ⟪b, y⟫ - ⟪c, (0 : X)⟫ ↔
      -A.adjoint y ∈ ProperCone.innerDual (K : Set X) ∧ 0 < ⟪b, y⟫ := by
  simp [IsHomogeneousSolution, and_assoc, and_iff_right_of_imp (fun h => le_of_lt h)]

theorem isHomogeneousSolution_dual_certificate_iff :
    IsHomogeneousSolution K A b c x 0 0 ∧ 0 < ⟪b, (0 : Y)⟫ - ⟪c, x⟫ ↔
      x ∈ K ∧ A x = 0 ∧ ⟪c, x⟫ < 0 := by
  simp [IsHomogeneousSolution, and_assoc, and_iff_right_of_imp (fun h => le_of_lt h)]

end Certificates

section Reduction

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  {K F : ProperCone ℝ X} {A : X →L[ℝ] Y} {b y : Y} {c : X} {ys : List Y}
  {u : coneSpan F} {τ : ℝ}

theorem FacialChain.primal_optimal_of_homogeneous (hc : FacialChain A b K ys F)
    (h : IsHomogeneousSolution (spanCone F) (A.comp (coneSpan F).subtypeL) b
      ((coneSpan F).subtypeL.adjoint c) u y τ) (hτ : 0 < τ) :
    (coneSpan F).subtypeL (τ⁻¹ • u) ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A b) :=
  (hc.image_minimizers_eq c).subset ⟨_, (h.optimal hτ).1, rfl⟩

theorem FacialChain.dual_optimal_of_homogeneous_iff (hc : FacialChain A b K ys F)
    (h : IsHomogeneousSolution (spanCone F) (A.comp (coneSpan F).subtypeL) b
      ((coneSpan F).subtypeL.adjoint c) u y τ) (hτ : 0 < τ) :
    τ⁻¹ • y ∈ minimizers (fun w => -⟪b, w⟫) (conicDualFeasible K A c) ↔
      c - A.adjoint (τ⁻¹ • y) ∈ ProperCone.innerDual (K : Set X) := by
  refine ⟨fun hy => hy.1, fun hk => mem_minimizers_neg_iff.mpr ?_⟩
  exact hc.dual_optimal_of_slack_mem (mem_minimizers_neg_iff.mp (h.optimal hτ).2).2 hk

end Reduction

end Optimlib
