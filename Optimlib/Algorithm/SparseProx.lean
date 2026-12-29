module

public import Optimlib.Algorithm.IdentifiedConvergence
public import Optimlib.Algorithm.ProximalErrorBound

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {r t γ : ℝ} {p : EuclideanSpace ℝ ι}

theorem prox_lassoPenalty (hr : 0 < r) (ht : 0 < t) (z : EuclideanSpace ℝ ι) (j : ι) :
    prox (lassoPenalty r) t z j = softThreshold (t * r) (z j) := by
  have hu := prox_mem_convexSubdiff (isProperFunction_lassoPenalty ι r)
    (convex_realEpigraph_lassoPenalty ι hr.le) (lowerSemicontinuous_lassoPenalty ι r) ht z
  obtain ⟨hb, he⟩ := (mem_convexSubdiff_lassoPenalty_iff hr).mp hu j
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at hb he
  have hc : ConvexOn ℝ univ (abs : ℝ → ℝ) :=
    (convexOn_norm convex_univ).congr fun x _ => Real.norm_eq_abs x
  have hl := continuous_coe_real_ereal.comp (continuous_abs : Continuous (abs : ℝ → ℝ))
  rw [← prox_abs (mul_pos ht hr)]
  symm
  apply (prox_eq_iff (isProperFunction_coe _) (convex_realEpigraph_coe_iff.mpr hc)
    hl.lowerSemicontinuous (mul_pos ht hr) _ _).mpr
  refine mem_convexSubdiff_coe_iff.mpr fun y => ?_
  have h := mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  rw [← abs_mul] at h
  rw [real_inner_smul_left, Real.inner_apply, mul_inv_rev, mul_assoc, ← le_sub_iff_add_le',
    inv_mul_le_iff₀ hr]
  linarith only [he, (le_abs_self _).trans h]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)

theorem proximalGradientStep_lasso [CompleteSpace K] (hr : 0 < r) (ht : 0 < t)
    (w : EuclideanSpace ℝ ι) (j : ι) :
    proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t w j =
      softThreshold (t * r) (w j - t * B.adjoint (B w - b) j) := by
  rw [proximalGradientStep, prox_lassoPenalty hr ht, (hasGradientAt_lassoSmooth B b w).gradient]
  rfl

theorem gradientMapping_lasso_eq_zero_iff [FiniteDimensional ℝ K] (hr : 0 < r) (ht : 0 < t)
    (w : EuclideanSpace ℝ ι) :
    gradientMapping (lassoSmooth B b) (lassoPenalty r) t w = 0 ↔
      -(B.adjoint (B w - b)) ∈ convexSubdiff (lassoPenalty r) w := by
  rw [gradientMapping_eq_zero_iff (convexOn_lassoSmooth B b) (differentiable_lassoSmooth B b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr.le)
    (lowerSemicontinuous_lassoPenalty ι r) ht, mem_minimizers_lassoSmooth_iff,
    lasso_minimizer_iff B b hr]

noncomputable def elasticNetPenalty (r γ : ℝ) (w : EuclideanSpace ℝ ι) : EReal :=
  ↑(r * VectorNorm.l1 ι w + γ / 2 * ‖w‖ ^ 2 : ℝ)

@[simp] theorem elasticNetPenalty_zero (r : ℝ) :
    (elasticNetPenalty r 0 : EuclideanSpace ℝ ι → EReal) = lassoPenalty r := by
  funext w
  simp [elasticNetPenalty, lassoPenalty]

theorem isProperFunction_elasticNetPenalty (ι : Type*) [Fintype ι] (r γ : ℝ) :
    IsProperFunction (elasticNetPenalty r γ : EuclideanSpace ℝ ι → EReal) :=
  isProperFunction_coe _

theorem lowerSemicontinuous_elasticNetPenalty (ι : Type*) [Fintype ι] (r γ : ℝ) :
    LowerSemicontinuous (elasticNetPenalty r γ : EuclideanSpace ℝ ι → EReal) := by
  have hc : Continuous (fun w : EuclideanSpace ℝ ι => r * ∑ j, |w j| + γ / 2 * ‖w‖ ^ 2) := by
    fun_prop
  exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous

theorem convex_realEpigraph_elasticNetPenalty (ι : Type*) [Fintype ι] (hr : 0 ≤ r) (hγ : 0 ≤ γ) :
    Convex ℝ (realEpigraph (elasticNetPenalty r γ : EuclideanSpace ℝ ι → EReal)) := by
  refine IsStronglyConvex.convex_realEpigraph ?_ (isProperFunction_elasticNetPenalty ι r γ) hγ
  simp only [IsStronglyConvex, elasticNetPenalty, ← EReal.coe_sub, add_sub_cancel_right]
  exact convex_realEpigraph_lassoPenalty ι hr

theorem prox_elasticNetPenalty (hr : 0 < r) (hγ : 0 ≤ γ) (ht : 0 < t)
    (z : EuclideanSpace ℝ ι) (j : ι) :
    prox (elasticNetPenalty r γ) t z j = softThreshold (t * r) (z j) / (1 + t * γ) := by
  let q := prox (lassoPenalty r) t z
  let w := (1 + t * γ)⁻¹ • q
  have hd : 0 < 1 + t * γ := by positivity
  have hu : t⁻¹ • (z - q) ∈ convexSubdiff (lassoPenalty r) q :=
    prox_mem_convexSubdiff (isProperFunction_lassoPenalty ι r)
      (convex_realEpigraph_lassoPenalty ι hr.le) (lowerSemicontinuous_lassoPenalty ι r) ht z
  have hw : t⁻¹ • (z - q) ∈ convexSubdiff (lassoPenalty r) w := by
    rw [mem_convexSubdiff_lassoPenalty_iff hr] at hu ⊢
    intro i
    refine ⟨(hu i).1, ?_⟩
    unfold w
    rw [PiLp.smul_apply _ _ q, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hd), mul_left_comm, (hu i).2, mul_left_comm]
  have he : t⁻¹ • (z - w) = t⁻¹ • (z - q) + γ • w := by
    rw [← sub_add_sub_cancel z q w, smul_add]
    congr 1
    have hq : q = (1 + t * γ) • w := (smul_inv_smul₀ hd.ne' q).symm
    rw [hq, add_smul, one_smul, add_sub_cancel_left, mul_smul, inv_smul_smul₀ ht.ne']
  have hp : prox (elasticNetPenalty r γ) t z = w := by
    rw [prox_eq_iff (isProperFunction_elasticNetPenalty ι r γ)
      (convex_realEpigraph_elasticNetPenalty ι hr.le hγ)
      (lowerSemicontinuous_elasticNetPenalty ι r γ) ht, he]
    refine mem_convexSubdiff_coe_iff.mpr fun y => ?_
    have h := mem_convexSubdiff_coe_iff.mp hw y
    have hs := mul_nonneg hγ (sq_nonneg ‖w - y‖)
    rw [norm_sub_sq_real] at hs
    rw [inner_add_left, real_inner_smul_left w, inner_sub_right w, real_inner_self_eq_norm_sq]
    linarith only [h, hs]
  rw [hp, ← prox_lassoPenalty hr ht, div_eq_inv_mul]
  rfl

theorem isStronglyConvex_elasticNet (hr : 0 ≤ r) (γ : ℝ) :
    IsStronglyConvex (compositeObjective (lassoSmooth B b) (elasticNetPenalty r γ)) γ := by
  simp only [IsStronglyConvex, compositeObjective, elasticNetPenalty, ← EReal.coe_add,
    ← EReal.coe_sub, ← add_assoc, add_sub_cancel_right]
  simp only [EReal.coe_add]
  exact convex_realEpigraph_compositeObjective (convexOn_lassoSmooth B b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr)

theorem exists_elasticNet_minimizer (hr : 0 < r) (hγ : 0 ≤ γ) :
    ∃ p, p ∈ minimizers (compositeValue (lassoSmooth B b) (elasticNetPenalty r γ))
      (effectiveDomain (elasticNetPenalty r γ)) := by
  rcases hγ.eq_or_lt with h | h
  · rw [← h, elasticNetPenalty_zero]
    exact (exists_lasso_minimizer B b hr).imp fun p => (mem_minimizers_lassoSmooth_iff B b r p).mpr
  have hg := isProperFunction_elasticNetPenalty ι r γ
  have hf : Continuous (lassoSmooth B b) := by unfold lassoSmooth; fun_prop
  obtain ⟨p, hp⟩ := (isStronglyConvex_elasticNet B b hr.le γ).exists_mem_convexSubdiff
    (isProperFunction_compositeObjective hg)
    (lowerSemicontinuous_compositeObjective hf (lowerSemicontinuous_elasticNetPenalty ι r γ)) h 0
  exact ⟨p, (isMinOn_compositeObjective_iff hg).mp
    ((zero_mem_convexSubdiff_iff (isProperFunction_compositeObjective hg) p).mp hp)⟩

theorem elasticNet_quadratic_le_gap (hr : 0 < r)
    (hp : p ∈ minimizers (compositeValue (lassoSmooth B b) (elasticNetPenalty r γ))
      (effectiveDomain (elasticNetPenalty r γ))) (w : EuclideanSpace ℝ ι) :
    γ * ‖w - p‖ ^ 2 / 2 ≤ compositeValue (lassoSmooth B b) (elasticNetPenalty r γ) w -
      compositeValue (lassoSmooth B b) (elasticNetPenalty r γ) p := by
  have hg := isProperFunction_elasticNetPenalty ι r γ
  have hw : w ∈ effectiveDomain (elasticNetPenalty r γ) := EReal.coe_ne_top _
  have hf := isProperFunction_compositeObjective (f := lassoSmooth B b) hg
  have hu := (zero_mem_convexSubdiff_iff hf p).mpr ((isMinOn_compositeObjective_iff hg).mpr hp)
  have h := (isStronglyConvex_elasticNet B b hr.le γ).quadratic_support hf hu
    (y := w) (by rwa [effectiveDomain_compositeObjective])
  rw [toReal_compositeObjective hg hp.1, inner_zero_left, add_zero,
    toReal_compositeObjective hg hw] at h
  linarith only [h]

theorem existsUnique_elasticNet_minimizer (hr : 0 < r) (hγ : 0 < γ) :
    ∃! p, p ∈ minimizers (compositeValue (lassoSmooth B b) (elasticNetPenalty r γ))
      (effectiveDomain (elasticNetPenalty r γ)) := by
  obtain ⟨p, hp⟩ := exists_elasticNet_minimizer B b hr hγ.le
  refine ⟨p, hp, fun w hw => ?_⟩
  have h := (elasticNet_quadratic_le_gap B b hr hp w).trans (sub_nonpos.mpr (hw.2 hp.1))
  by_contra hne
  exact (div_pos (mul_pos hγ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr hne)))) zero_lt_two).not_ge h

theorem hasCompositeQuadraticGrowth_elasticNet (hr : 0 < r) (hγ : 0 < γ)
    (hp : p ∈ minimizers (compositeValue (lassoSmooth B b) (elasticNetPenalty r γ))
      (effectiveDomain (elasticNetPenalty r γ))) (c : ℝ) :
    HasCompositeQuadraticGrowth (lassoSmooth B b) (elasticNetPenalty r γ) p γ c := by
  refine ⟨hp, fun w _ => le_trans ?_ (elasticNet_quadratic_le_gap B b hr hp w)⟩
  have h := Metric.infDist_le_dist_of_mem (x := w) hp
  rw [dist_eq_norm] at h
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ Metric.infDist_nonneg h 2) hγ.le) zero_le_two

end Optimlib
