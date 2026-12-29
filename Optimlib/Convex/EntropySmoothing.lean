module

public import Optimlib.Convex.LogSumExp
public import Optimlib.Convex.NesterovSmoothing
import Optimlib.Convex.ConjugateCalculus

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace
open Real Set

namespace Optimlib

variable {ι : Type*} [Fintype ι] {τ : ℝ}

theorem strongConvexOn_negEntropy :
    StrongConvexOn (probabilitySimplex ι) 1 negEntropy := by
  rw [strongConvexOn_iff_convex]
  have he (p : EuclideanSpace ℝ ι) :
      negEntropy p - 1 / 2 * ‖p‖ ^ 2 = ∑ i, (p i * log (p i) - p i ^ 2 / 2) := by
    simp only [negEntropy, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs,
      Finset.sum_sub_distrib, ← Finset.sum_div]
    ring
  refine ⟨convex_probabilitySimplex ι, fun p hp q hq a b ha hb hab => ?_⟩
  simp only [he, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => convexOn_mul_log_sub_half_sq.2
    (probabilitySimplex_apply_mem_Icc hp i) (probabilitySimplex_apply_mem_Icc hq i) ha hb hab

noncomputable def shiftedNegEntropy (p : EuclideanSpace ℝ ι) : ℝ :=
  negEntropy p + log (Fintype.card ι)

variable [Nonempty ι]

theorem isSmoothingData_shiftedNegEntropy (ι : Type*) [Fintype ι] [Nonempty ι] :
    IsSmoothingData (convexIndicator (probabilitySimplex ι)) shiftedNegEntropy 1
      (log (Fintype.card ι)) := by
  refine ⟨isProperFunction_convexIndicator_iff.mpr (probabilitySimplex_nonempty ι),
    convex_realEpigraph_convexIndicator (convex_probabilitySimplex ι), ?_, ?_,
    (continuous_negEntropy.add continuous_const).continuousOn, ?_, one_pos, ?_⟩
  · rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
    exact (isClosed_probabilitySimplex ι).prod isClosed_Ici
  · rw [effectiveDomain_convexIndicator]
    exact isCompact_probabilitySimplex ι
  · rw [effectiveDomain_convexIndicator, strongConvexOn_iff_convex]
    refine ((strongConvexOn_iff_convex.mp strongConvexOn_negEntropy).add_const
      (log (Fintype.card ι))).congr ?_
    intro p _
    simp only [Pi.add_apply, shiftedNegEntropy]
    ring
  · rw [effectiveDomain_convexIndicator]
    intro p hp
    refine ⟨?_, add_le_of_nonpos_left ?_⟩
    · have h := inner_sub_negEntropy_le_logSumExp 0 hp
      simp [logSumExp] at h
      unfold shiftedNegEntropy
      linarith
    · exact Finset.sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (hp.1 i)
        (log_nonpos (hp.1 i) (probabilitySimplex_apply_mem_Icc hp i).2)

theorem supportFunction_probabilitySimplex (x : EuclideanSpace ℝ ι) :
    supportFunction (probabilitySimplex ι) x = ((⨆ i, x i : ℝ) : EReal) := by
  classical
  apply le_antisymm
  · refine iSup₂_le fun p hp => EReal.coe_le_coe ?_
    simp only [PiLp.inner_apply, Real.inner_apply]
    calc
      _ ≤ ∑ i, (⨆ j, x j) * p i := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range x.ofLp) i) (hp.1 i)
      _ = _ := by rw [← Finset.mul_sum, hp.2, mul_one]
  · obtain ⟨i, hi⟩ := Finite.exists_max x.ofLp
    let p : EuclideanSpace ℝ ι := WithLp.toLp 2 fun j => if j = i then 1 else 0
    have hp : p ∈ probabilitySimplex ι := by simp [mem_probabilitySimplex, p, apply_ite]
    refine le_iSup₂_of_le p hp (EReal.coe_le_coe ?_)
    simpa [p, PiLp.inner_apply] using ciSup_le hi

theorem fenchelConjugate_regularized_simplex (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    fenchelConjugate (regularizedPenalty (convexIndicator (probabilitySimplex ι))
      shiftedNegEntropy τ) x =
      ((τ * logSumExp (τ⁻¹ • x) - τ * log (Fintype.card ι) : ℝ) : EReal) := by
  have he : regularizedPenalty (convexIndicator (probabilitySimplex ι)) shiftedNegEntropy τ =
      fun p => (τ : EReal) * simplexNegEntropy p + ↑(⟪0, p⟫ + τ * log (Fintype.card ι)) := by
    funext p
    by_cases hp : p ∈ probabilitySimplex ι
    · simp [regularizedPenalty, hp, shiftedNegEntropy, simplexNegEntropy_of_mem hp, mul_add]
    · rw [regularizedPenalty, convexIndicator_of_notMem hp, EReal.top_add_coe,
        simplexNegEntropy_of_notMem hp, EReal.coe_mul_top_of_pos hτ, EReal.top_add_coe]
  rw [he, fenchelConjugate_add_affine, sub_zero, fenchelConjugate_mul _ hτ,
    fenchelConjugate_simplexNegEntropy, EReal.coe_sub, EReal.coe_mul, EReal.coe_mul]

theorem entropySmoothing_bounds (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    τ * logSumExp (τ⁻¹ • x) - τ * log (Fintype.card ι) ≤ ⨆ i, x i ∧
    (⨆ i, x i) ≤ τ * logSumExp (τ⁻¹ • x) := by
  simpa only [conjugateObjective, ContinuousLinearMap.id_apply, fenchelConjugate_regularized_simplex hτ,
    fenchelConjugate_convexIndicator, supportFunction_probabilitySimplex, EReal.toReal_coe,
    sub_add_cancel] using (isSmoothingData_shiftedNegEntropy ι).sandwich
      (ContinuousLinearMap.id ℝ _) hτ x

theorem hasGradientAt_entropySmoothing (hτ : 0 < τ) (x : EuclideanSpace ℝ ι) :
    HasGradientAt (fun y => τ * logSumExp (τ⁻¹ • y) - τ * log (Fintype.card ι))
      (softmax (τ⁻¹ • x)) x := by
  have hp := softmax_mem_probabilitySimplex (τ⁻¹ • x)
  have he := (inner_sub_negEntropy_eq_logSumExp_iff _ hp).mpr rfl
  rw [real_inner_smul_left] at he
  have heq : fenchelConjugate (regularizedPenalty (convexIndicator (probabilitySimplex ι))
      shiftedNegEntropy τ) x = (↑⟪x, softmax (τ⁻¹ • x)⟫ : EReal) -
        regularizedPenalty (convexIndicator (probabilitySimplex ι)) shiftedNegEntropy τ
          (softmax (τ⁻¹ • x)) := by
    rw [fenchelConjugate_regularized_simplex hτ, regularizedPenalty,
      convexIndicator_of_mem hp, zero_add, ← EReal.coe_sub, ← he, shiftedNegEntropy]
    congr 1
    field_simp
    ring
  simpa only [fenchelConjugate_regularized_simplex hτ, EReal.toReal_coe] using
    (isSmoothingData_shiftedNegEntropy ι).hasGradientAt_of_eq hτ heq

end Optimlib
