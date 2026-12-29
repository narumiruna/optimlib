module

public import Optimlib.Algorithm.RankIdentification
public import Optimlib.Algorithm.SingularValueThresholding
public import Optimlib.Convex.ObservationMask
import Optimlib.Problem.Existence

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {r t : ℝ}

theorem norm_le_nuclearNorm (X : EuclideanSpace ℝ (ι × κ)) : ‖X‖ ≤ nuclearNorm X := by
  let S := thinSVD (frobeniusEquiv ι κ X)
  apply le_of_sq_le_sq _ (nuclearNorm_nonneg X)
  rw [← real_inner_self_eq_norm_sq, S.inner_eq_sum, S.nuclearNorm_eq_sum]
  simp only [S.apply_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
    S.left_orthonormal.norm_eq_one, one_pow, mul_one, ← sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => (S.pos i).le

variable (Ω : Finset (ι × κ)) (D : EuclideanSpace ℝ (ι × κ))

noncomputable def matrixCompletionObjective (r : ℝ) (X : EuclideanSpace ℝ (ι × κ)) : ℝ :=
  matrixCompletionSmooth Ω D X + r * nuclearNorm X

theorem compositeValue_matrixCompletionSmooth (r : ℝ) :
    compositeValue (matrixCompletionSmooth Ω D) (nuclearPenalty r) =
      matrixCompletionObjective Ω D r := by
  funext X
  rw [compositeValue, nuclearPenalty, EReal.toReal_coe]
  rfl

theorem mem_minimizers_matrixCompletionSmooth_iff (r : ℝ) (P : EuclideanSpace ℝ (ι × κ)) :
    P ∈ minimizers (compositeValue (matrixCompletionSmooth Ω D) (nuclearPenalty r))
      (effectiveDomain (nuclearPenalty r)) ↔
      IsMinOn (matrixCompletionObjective Ω D r) Set.univ P := by
  rw [compositeValue_matrixCompletionSmooth]
  unfold nuclearPenalty
  rw [effectiveDomain_coe, mem_minimizers_iff, and_iff_right (Set.mem_univ P)]

theorem exists_matrixCompletion_minimizer (hr : 0 < r) :
    ∃ P, IsMinOn (matrixCompletionObjective Ω D r) Set.univ P := by
  have hc : Continuous (matrixCompletionObjective Ω D r) :=
    (differentiable_matrixCompletionSmooth Ω D).continuous.add
      (continuous_const.mul continuous_nuclearNorm)
  have hle (X : EuclideanSpace ℝ (ι × κ)) : r * ‖X‖ ≤ matrixCompletionObjective Ω D r X := by
    refine le_add_of_nonneg_of_le ?_ (mul_le_mul_of_nonneg_left (norm_le_nuclearNorm X) hr.le)
    unfold matrixCompletionSmooth
    positivity
  obtain ⟨P, hP⟩ := minimizers_nonempty_of_coercive isClosed_univ Set.univ_nonempty
    hc.continuousOn.lowerSemicontinuousOn
    (tendsto_atTop_mono hle ((tendsto_norm_cobounded_atTop.const_mul_atTop hr).mono_left
      inf_le_left))
  exact ⟨P, hP.2⟩

theorem matrixCompletion_minimizer_iff (hr : 0 < r) (P : EuclideanSpace ℝ (ι × κ)) :
    IsMinOn (matrixCompletionObjective Ω D r) Set.univ P ↔
      -observationMask Ω (P - D) ∈ convexSubdiff (nuclearPenalty r) P := by
  have hg := isProperFunction_nuclearPenalty ι κ r
  rw [← mem_minimizers_matrixCompletionSmooth_iff, ← isMinOn_compositeObjective_iff hg,
    ← zero_mem_convexSubdiff_iff (isProperFunction_compositeObjective hg),
    mem_convexSubdiff_compositeObjective_iff (convexOn_matrixCompletionSmooth Ω D)
      (differentiable_matrixCompletionSmooth Ω D) hg (convex_realEpigraph_nuclearPenalty ι κ hr.le),
    zero_sub, gradient_matrixCompletionSmooth]

theorem matrixCompletionStep_eq (hr : 0 < r) (ht : 0 < t) (X : EuclideanSpace ℝ (ι × κ)) :
    proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty r) t X =
      singularValueThreshold (t * r) (X - t • observationMask Ω (X - D)) := by
  rw [proximalGradientStep, gradient_matrixCompletionSmooth, prox_nuclearPenalty hr ht]

theorem matrixCompletionStep_one (hr : 0 < r) (X : EuclideanSpace ℝ (ι × κ)) :
    proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty r) 1 X =
      singularValueThreshold r (observationMask Ω D + (X - observationMask Ω X)) := by
  rw [matrixCompletionStep_eq Ω D hr zero_lt_one, one_mul, one_smul, map_sub,
    sub_sub_eq_add_sub, add_comm X, add_sub_assoc]

theorem matrixCompletion_full_step_minimizer (hr : 0 < r) (X : EuclideanSpace ℝ (ι × κ)) :
    IsMinOn (matrixCompletionObjective Finset.univ D r) Set.univ
      (proximalGradientStep (matrixCompletionSmooth Finset.univ D) (nuclearPenalty r) 1 X) := by
  rw [← mem_minimizers_matrixCompletionSmooth_iff,
    ← proximalGradientStep_eq_self_iff (convexOn_matrixCompletionSmooth _ _)
      (differentiable_matrixCompletionSmooth _ _) (isProperFunction_nuclearPenalty ι κ r)
      (convex_realEpigraph_nuclearPenalty ι κ hr.le) (lowerSemicontinuous_nuclearPenalty ι κ r)
      zero_lt_one]
  simp only [matrixCompletionStep_one _ _ hr, observationMask_univ, sub_self, add_zero]

variable {X : ℕ → EuclideanSpace ℝ (ι × κ)} {P : EuclideanSpace ℝ (ι × κ)}

theorem matrixCompletion_gap_le (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1)
    (hp : IsMinOn (matrixCompletionObjective Ω D r) Set.univ P)
    (hs : ∀ k, X (k + 1) =
      proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty r) t (X k))
    {k : ℕ} (hk : 0 < k) :
    matrixCompletionObjective Ω D r (X k) - matrixCompletionObjective Ω D r P ≤
      ‖X 0 - P‖ ^ 2 / (2 * t * k) := by
  rw [← compositeValue_matrixCompletionSmooth]
  exact proximalGradient_gap_le (convexOn_matrixCompletionSmooth Ω D)
    (differentiable_matrixCompletionSmooth Ω D) (lipschitzWith_gradient_matrixCompletionSmooth Ω D)
    (isProperFunction_nuclearPenalty ι κ r) (convex_realEpigraph_nuclearPenalty ι κ hr.le)
    (lowerSemicontinuous_nuclearPenalty ι κ r) ht (by simpa using ht1)
    ((mem_minimizers_matrixCompletionSmooth_iff Ω D r P).mpr hp) hs hk

theorem matrixCompletion_tendsto (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1)
    (hs : ∀ k, X (k + 1) =
      proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty r) t (X k)) :
    ∃ P, IsMinOn (matrixCompletionObjective Ω D r) Set.univ P ∧ Tendsto X atTop (𝓝 P) := by
  obtain ⟨Q, hQ⟩ := exists_matrixCompletion_minimizer Ω D hr
  obtain ⟨P, hP, hx⟩ := proximalGradient_tendsto (convexOn_matrixCompletionSmooth Ω D)
    (differentiable_matrixCompletionSmooth Ω D) (lipschitzWith_gradient_matrixCompletionSmooth Ω D)
    (isProperFunction_nuclearPenalty ι κ r) (convex_realEpigraph_nuclearPenalty ι κ hr.le)
    (lowerSemicontinuous_nuclearPenalty ι κ r) ht (by simpa using ht1)
    ⟨Q, (mem_minimizers_matrixCompletionSmooth_iff Ω D r Q).mpr hQ⟩ hs
  exact ⟨P, (mem_minimizers_matrixCompletionSmooth_iff Ω D r P).mp hP, hx⟩

theorem matrixCompletion_identifies_rank (hr : 0 < r) (ht : 0 < t)
    (hs : ∀ k, X (k + 1) =
      proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty r) t (X k))
    (hx : Tendsto X atTop (𝓝 P)) {W : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}
    (hu : frobeniusEquiv ι κ (-observationMask Ω (P - D)) =
      r • operatorPolar (frobeniusEquiv ι κ P) + W)
    (hk : LinearMap.range (frobeniusEquiv ι κ P).adjoint.toLinearMap ≤ LinearMap.ker W.toLinearMap)
    (hw : LinearMap.range W.toLinearMap ≤ (LinearMap.range (frobeniusEquiv ι κ P).toLinearMap)ᗮ)
    (hn : ‖W‖ < r) : ∀ᶠ k in atTop, matrixRank (X k) = matrixRank P := by
  apply proximalGradient_identifies_rank hr (lipschitzWith_gradient_matrixCompletionSmooth Ω D)
    ht hs hx _ hk hw hn
  rwa [gradient_matrixCompletionSmooth]

end Optimlib
