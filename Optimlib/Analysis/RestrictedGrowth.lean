module

public import Optimlib.Optimality.QuadraticGrowth
import Mathlib.Analysis.InnerProductSpace.EuclideanDist

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : E}

private theorem hasQuadraticGrowthOn_univ_of_pos_directionalSecond {f : E → ℝ}
    (hm : IsLocalMin f a) (hf : ContDiffAt ℝ 2 f a)
    (hpos : ∀ d : E, d ≠ 0 → 0 < directionalSecond f a d) :
    HasQuadraticGrowthOn f univ a := by
  have hk : NLP.KKT f (0 : Empty → E → ℝ) (0 : Empty → E → ℝ) a 0 0 := by
    constructor
    · simp [NLP.feasibleSet]
    · simp
    · simp
    · simp [gradient, hm.fderiv_eq_zero]
  have he : NLP.lagrangian f (0 : Empty → E → ℝ) (0 : Empty → E → ℝ) 0 0 = f := by
    funext x
    simp [NLP.lagrangian]
  have h := hk.hasQuadraticGrowthOn hf (by simp) (by simp) (by
    intro d _ hne
    simpa only [NLP.lagrangianHessian, he] using hpos d hne)
  simpa [NLP.feasibleSet] using h

end Inner

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : E} {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {F : H → ℝ} {M : Set H} {p : H} {φ : E → H} {ψ : H → E}

theorem hasQuadraticGrowthOn_of_chart (hm : IsLocalMinOn F M p)
    (hφ : DifferentiableAt ℝ φ a) (ha : φ a = p) (hM : ∀ᶠ z in 𝓝 a, φ z ∈ M)
    (hψ : Tendsto ψ (𝓝[M] p) (𝓝 a)) (hinv : ∀ᶠ x in 𝓝[M] p, φ (ψ x) = x)
    (hf : ContDiffAt ℝ 2 (F ∘ φ) a)
    (hpos : ∀ d : E, d ≠ 0 → 0 < directionalSecond (F ∘ φ) a d) :
    HasQuadraticGrowthOn F M p := by
  subst p
  have hlim : Tendsto φ (𝓝 a) (𝓝[M] (φ a)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ.continuousAt, hM⟩
  have hmin : IsLocalMin (F ∘ φ) a := hlim.eventually hm
  let e := toEuclidean (E := E)
  have hmin' : IsLocalMin ((F ∘ φ) ∘ e.symm) (e a) :=
    IsLocalMin.comp_continuous (by simpa using hmin) e.symm.continuous.continuousAt
  have hf' : ContDiffAt ℝ 2 ((F ∘ φ) ∘ e.symm) (e a) :=
    ContDiffAt.comp _ (by simpa using hf) e.symm.contDiff.contDiffAt
  have hpos' : ∀ d, d ≠ 0 → 0 < directionalSecond ((F ∘ φ) ∘ e.symm) (e a) d := by
    intro d hd
    have h := hpos (e.symm d) (by simpa using hd)
    rw [← iteratedDeriv_two_line hf] at h
    rw [← iteratedDeriv_two_line hf']
    simpa only [Function.comp_apply, map_add, map_smul, e.symm_apply_apply] using h
  obtain ⟨_, c, hc, hq⟩ := hasQuadraticGrowthOn_univ_of_pos_directionalSecond hmin' hf' hpos'
  rw [nhdsWithin_univ] at hq
  have hd : DifferentiableAt ℝ (φ ∘ e.symm) (e a) :=
    DifferentiableAt.comp _ (by simpa using hφ) e.symm.differentiableAt
  obtain ⟨K, hK, hbound⟩ := hd.isBigO_sub.exists_pos
  have he := (e.continuous.tendsto a).comp hψ
  refine ⟨hM.self_of_nhds, c / K ^ 2, by positivity, ?_⟩
  filter_upwards [hinv, he.eventually hq, he.eventually hbound.bound] with x hx hq' hb
  simp only [Function.comp_apply, e.symm_apply_apply, hx] at hq' hb
  refine le_trans (add_le_add_right ?_ _) hq'
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  linarith only [mul_le_mul_of_nonneg_left hs hc.le]

end Optimlib
