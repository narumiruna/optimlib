module

public import Optimlib.Convex.ConjugateCalculus
public import Optimlib.Convex.ConjugatePower
public import Optimlib.Duality.FenchelGap
public import Optimlib.Problem.Existence

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {r : ℝ} {u w p : EuclideanSpace ℝ ι}

noncomputable def lassoPenalty (r : ℝ) (w : EuclideanSpace ℝ ι) : EReal :=
  ↑(r * VectorNorm.l1 ι w)

theorem isProperFunction_lassoPenalty (ι : Type*) [Fintype ι] (r : ℝ) :
    IsProperFunction (lassoPenalty r : EuclideanSpace ℝ ι → EReal) :=
  isProperFunction_coe _

theorem lowerSemicontinuous_lassoPenalty (ι : Type*) [Fintype ι] (r : ℝ) :
    LowerSemicontinuous (lassoPenalty r : EuclideanSpace ℝ ι → EReal) := by
  have hc : Continuous (fun w : EuclideanSpace ℝ ι => r * ∑ j, |w j|) := by fun_prop
  exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous

theorem convex_realEpigraph_lassoPenalty (ι : Type*) [Fintype ι] (hr : 0 ≤ r) :
    Convex ℝ (realEpigraph (lassoPenalty r : EuclideanSpace ℝ ι → EReal)) :=
  convex_realEpigraph_coe_iff.mpr ((VectorNorm.l1 ι).toSeminorm.convexOn.smul hr)

theorem fenchelConjugate_lassoPenalty (hr : 0 < r) (u : EuclideanSpace ℝ ι) :
    fenchelConjugate (lassoPenalty r) u = convexIndicator {v | VectorNorm.linfty ι v ≤ r} u := by
  have he : (lassoPenalty r : EuclideanSpace ℝ ι → EReal) =
      fun w => (VectorNorm.l1 ι (r • w) : EReal) := by
    funext w
    rw [lassoPenalty, map_smul_eq_mul, Real.norm_of_nonneg hr.le]
  rw [he, fenchelConjugate_comp_smul (fun w => (VectorNorm.l1 ι w : EReal)) hr.ne',
    fenchelConjugate_vectorNorm, dualNorm_l1]
  have h : VectorNorm.linfty ι (r⁻¹ • u) ≤ 1 ↔ VectorNorm.linfty ι u ≤ r := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
  by_cases hu : VectorNorm.linfty ι u ≤ r
  · rw [convexIndicator_of_mem (h.mpr hu), convexIndicator_of_mem hu]
  · rw [convexIndicator_of_notMem (mt h.mp hu), convexIndicator_of_notMem hu]

theorem mem_convexSubdiff_lassoPenalty_iff (hr : 0 < r) :
    u ∈ convexSubdiff (lassoPenalty r) w ↔ ∀ j, |u j| ≤ r ∧ u j * w j = r * |w j| := by
  rw [← fenchelYoung_eq_iff (isProperFunction_lassoPenalty ι r), fenchelConjugate_lassoPenalty hr,
    lassoPenalty]
  have hbox : VectorNorm.linfty ι u ≤ r ↔ ∀ j, |u j| ≤ r :=
    pi_norm_le_iff_of_nonneg (x := u.ofLp) hr.le
  by_cases hu : VectorNorm.linfty ι u ≤ r
  · rw [convexIndicator_of_mem hu, add_zero, EReal.coe_eq_coe_iff]
    have h := hbox.mp hu
    change ⟪u, w⟫ = r * (∑ j, |w j|) ↔ _
    simp only [PiLp.inner_apply, Real.inner_apply, Finset.mul_sum, h, true_and]
    rw [Finset.sum_eq_sum_iff_of_le]
    · simp
    · intro j _
      exact (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h j) (abs_nonneg _))
  · rw [convexIndicator_of_notMem hu, EReal.coe_add_top]
    exact iff_of_false (EReal.coe_ne_top _) fun h => hu (hbox.mpr fun j => (h j).1)

variable {K : Type*} [NormedAddCommGroup K]

noncomputable def lassoLoss (b z : K) : EReal := ↑(‖z - b‖ ^ 2 / 2 : ℝ)

theorem isProperFunction_lassoLoss (b : K) : IsProperFunction (lassoLoss b) :=
  isProperFunction_coe _

theorem lowerSemicontinuous_lassoLoss (b : K) : LowerSemicontinuous (lassoLoss b) := by
  have hc : Continuous (fun z : K => ‖z - b‖ ^ 2 / 2) := by fun_prop
  exact (continuous_coe_real_ereal.comp hc).lowerSemicontinuous

variable [InnerProductSpace ℝ K]

theorem isStronglyConvex_lassoLoss (b : K) : IsStronglyConvex (lassoLoss b) 1 := by
  unfold lassoLoss
  rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  apply ((convexOn_const (‖b‖ ^ 2 / 2) convex_univ).sub
    ((innerₗ K b).concaveOn convex_univ)).congr
  intro z _
  change ‖b‖ ^ 2 / 2 - ⟪b, z⟫ = ‖z - b‖ ^ 2 / 2 - 1 / 2 * ‖z‖ ^ 2
  rw [norm_sub_sq_real, real_inner_comm b z]
  ring

theorem convex_realEpigraph_lassoLoss (b : K) : Convex ℝ (realEpigraph (lassoLoss b)) :=
  (isStronglyConvex_lassoLoss b).convex_realEpigraph (isProperFunction_lassoLoss b) zero_le_one

theorem fenchelConjugate_lassoLoss (b y : K) :
    fenchelConjugate (lassoLoss b) y = ↑(‖y‖ ^ 2 / 2 + ⟪y, b⟫ : ℝ) := by
  have h := fenchelConjugate_translate (fun z : K => ↑(‖z‖ ^ 2 / 2 : ℝ)) b y
  rw [fenchelConjugate_halfNormSq, ← EReal.coe_add] at h
  exact h

theorem isStronglyConvex_fenchelConjugate_lassoLoss (b : K) :
    IsStronglyConvex (fenchelConjugate (lassoLoss b)) 1 := by
  rw [funext (fenchelConjugate_lassoLoss b), isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  apply ((innerₗ K b).convexOn convex_univ).congr
  intro y _
  change ⟪b, y⟫ = ‖y‖ ^ 2 / 2 + ⟪y, b⟫ - 1 / 2 * ‖y‖ ^ 2
  rw [real_inner_comm]
  ring

theorem fenchelYoungGap_lassoLoss (b z y : K) :
    fenchelYoungGap (lassoLoss b) z y = ↑(‖y - (z - b)‖ ^ 2 / 2 : ℝ) := by
  rw [fenchelYoungGap, fenchelConjugate_lassoLoss, lassoLoss, ← EReal.coe_add,
    ← EReal.coe_sub, EReal.coe_eq_coe_iff, norm_sub_sq_real y, inner_sub_right]
  ring

theorem mem_convexSubdiff_lassoLoss_iff {b z y : K} :
    y ∈ convexSubdiff (lassoLoss b) z ↔ y = z - b := by
  rw [← epsilonSubdiff_zero, ← fenchelYoungGap_le_iff (isProperFunction_lassoLoss b),
    fenchelYoungGap_lassoLoss, EReal.coe_le_coe_iff, div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    zero_mul, sq_nonpos_iff, norm_eq_zero, sub_eq_zero]

variable (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)

noncomputable def lassoObjective (r : ℝ) (w : EuclideanSpace ℝ ι) : ℝ :=
  ‖B w - b‖ ^ 2 / 2 + r * VectorNorm.l1 ι w

theorem exists_lasso_minimizer (hr : 0 < r) :
    ∃ p, IsMinOn (lassoObjective B b r) univ p := by
  have hc : Continuous (lassoObjective B b r) := by
    change Continuous (fun w : EuclideanSpace ℝ ι => ‖B w - b‖ ^ 2 / 2 + r * ∑ i, |w i|)
    fun_prop
  have hle (w : EuclideanSpace ℝ ι) : r * ‖w‖ ≤ lassoObjective B b r w := by
    refine le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hr.le)
    apply le_of_sq_le_sq _ (apply_nonneg (VectorNorm.l1 ι) w)
    change ‖w‖ ^ 2 ≤ (∑ i, |w i|) ^ 2
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
  obtain ⟨p, hp⟩ := minimizers_nonempty_of_coercive isClosed_univ univ_nonempty
    hc.continuousOn.lowerSemicontinuousOn
    (Filter.tendsto_atTop_mono hle ((tendsto_norm_cobounded_atTop.const_mul_atTop hr).mono_left
      inf_le_left))
  exact ⟨p, hp.2⟩

theorem lassoObjective_coe (r : ℝ) (w : EuclideanSpace ℝ ι) :
    lassoPenalty r w + lassoLoss b (B w) = (lassoObjective B b r w : EReal) := by
  rw [lassoPenalty, lassoLoss, lassoObjective, add_comm, ← EReal.coe_add]

noncomputable def lassoGap (r : ℝ) (w : EuclideanSpace ℝ ι) (y : K) : ℝ :=
  lassoObjective B b r w + (‖y‖ ^ 2 / 2 + ⟪y, b⟫)

variable [FiniteDimensional ℝ K] {y : K}

theorem lasso_dual_eq (hr : 0 < r) (y : K) :
    fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap y =
      if VectorNorm.linfty ι (B.adjoint y) ≤ r then ↑(-(‖y‖ ^ 2 / 2 + ⟪y, b⟫) : ℝ)
      else ⊥ := by
  rw [fenchelDual, fenchelConjugate_lassoPenalty hr, fenchelConjugate_lassoLoss,
    B.adjoint_toLinearMap, ContinuousLinearMap.coe_coe]
  have he := map_neg_eq_map (VectorNorm.linfty ι) (B.adjoint y)
  split
  next hy => rw [convexIndicator_of_mem (he.le.trans hy), neg_zero, zero_sub, EReal.coe_neg]
  next hy =>
    rw [convexIndicator_of_notMem (fun h => hy (he.ge.trans h)), EReal.neg_top, EReal.bot_sub]

theorem lasso_dual_feasible_iff (hr : 0 < r) (y : K) :
    fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap y ≠ ⊥ ↔
      VectorNorm.linfty ι (B.adjoint y) ≤ r := by
  rw [lasso_dual_eq B b hr]
  split
  next hy => exact iff_of_true (EReal.coe_ne_bot _) hy
  next hy => exact iff_of_false (not_ne_iff.mpr rfl) hy

theorem lasso_gap_eq (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hy : VectorNorm.linfty ι (B.adjoint y) ≤ r) :
    fenchelGap (lassoPenalty r) (lassoLoss b) B.toLinearMap w y =
      (lassoGap B b r w y : EReal) := by
  rw [fenchelGap, lasso_dual_eq B b hr, ite_eq_left hy, ContinuousLinearMap.coe_coe,
    lassoObjective_coe, ← EReal.coe_sub, sub_neg_eq_add, lassoGap]

theorem lasso_gap_eq_top (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hy : r < VectorNorm.linfty ι (B.adjoint y)) :
    fenchelGap (lassoPenalty r) (lassoLoss b) B.toLinearMap w y = ⊤ := by
  rw [fenchelGap, lasso_dual_eq B b hr, ite_eq_right hy.not_ge, ContinuousLinearMap.coe_coe,
    lassoObjective_coe, EReal.coe_sub_bot]

private theorem lasso_dual_le (r : ℝ) (w : EuclideanSpace ℝ ι) (y : K) :
    fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap y ≤
      (lassoObjective B b r w : EReal) := by
  have hf := isProperFunction_lassoPenalty ι r
  have hg := isProperFunction_lassoLoss b
  rw [← lassoObjective_coe]
  exact (fenchelWeakDuality B.toLinearMap hf hg y).trans
    (iInf_le (fun z => lassoPenalty r z + lassoLoss b (B z)) w)

private theorem lasso_optimality_iff (r : ℝ) (p : EuclideanSpace ℝ ι) (y : K) :
    (lassoObjective B b r p : EReal) ≤ fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap y ↔
      -(B.adjoint y) ∈ convexSubdiff (lassoPenalty r) p ∧ y = B p - b := by
  have hf := isProperFunction_lassoPenalty ι r
  have hg := isProperFunction_lassoLoss b
  have h := fenchelGap_eq_zero_iff B.toLinearMap hf hg (x := p) (y := y)
  rw [le_antisymm_iff, and_iff_left (fenchelGap_nonneg _ hf hg p y), ← EReal.coe_zero,
    fenchelGap_le_iff, EReal.coe_zero, add_zero, B.adjoint_toLinearMap,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, lassoObjective_coe,
    mem_convexSubdiff_lassoLoss_iff] at h
  exact h

theorem lasso_minimizer_iff (hr : 0 < r) :
    IsMinOn (lassoObjective B b r) univ p ↔
      -(B.adjoint (B p - b)) ∈ convexSubdiff (lassoPenalty r) p := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hp
    have hf := isProperFunction_lassoPenalty ι r
    have hg := isProperFunction_lassoLoss b
    have hmin : (⨅ w, lassoPenalty r w + lassoLoss b (B w)) = (lassoObjective B b r p : EReal) := by
      simp only [lassoObjective_coe]
      exact le_antisymm (iInf_le _ p) (le_iInf fun w => EReal.coe_le_coe (hp w))
    obtain ⟨y, hy⟩ := exists_fenchelDual_eq_of_ri B.toLinearMap hf hg
      (convex_realEpigraph_lassoPenalty ι hr.le) (convex_realEpigraph_lassoLoss b)
      (by
        unfold lassoPenalty lassoLoss
        simp only [effectiveDomain_coe]
        exact ⟨p, interior_subset_intrinsicInterior (by simp),
          interior_subset_intrinsicInterior (by simp)⟩)
      (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hmin.ge)
    obtain ⟨hu, rfl⟩ := (lasso_optimality_iff B b r p y).mp (hy.trans hmin).ge
    exact hu
  · intro hu w
    exact EReal.coe_le_coe_iff.mp (((lasso_optimality_iff B b r p (B p - b)).mpr
      ⟨hu, rfl⟩).trans (lasso_dual_le B b r w _))

theorem lasso_dual_eq_objective (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p) :
    fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap (B p - b) =
      (lassoObjective B b r p : EReal) :=
  le_antisymm (lasso_dual_le B b r p _)
    ((lasso_optimality_iff B b r p _).mpr ⟨(lasso_minimizer_iff B b hr).mp hp, rfl⟩)

theorem lasso_dual_optimal_iff (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p) :
    IsMaxOn (fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap) univ y ↔
      y = B p - b := by
  have h := (lasso_dual_eq_objective B b hr hp).ge
  rw [isMaxOn_univ_iff]
  constructor
  · exact fun hy => ((lasso_optimality_iff B b r p y).mp (h.trans (hy _))).2
  · rintro rfl z
    exact (lasso_dual_le B b r p z).trans h

theorem existsUnique_lasso_dual (hr : 0 < r) :
    ∃! y, IsMaxOn (fenchelDual (lassoPenalty r) (lassoLoss b) B.toLinearMap) univ y := by
  obtain ⟨p, hp⟩ := exists_lasso_minimizer B b hr
  exact ⟨B p - b, (lasso_dual_optimal_iff B b hr hp).mpr rfl,
    fun y hy => (lasso_dual_optimal_iff B b hr hp).mp hy⟩

theorem quadratic_le_lassoGap (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hy : VectorNorm.linfty ι (B.adjoint y) ≤ r) :
    ‖y - (B w - b)‖ ^ 2 / 2 ≤ lassoGap B b r w y := by
  have hf := isProperFunction_lassoPenalty ι r
  have hg := isProperFunction_lassoLoss b
  rw [← EReal.coe_le_coe_iff, ← lasso_gap_eq B b hr w hy, ← fenchelYoungGap_lassoLoss,
    fenchelGap_eq_add B.toLinearMap hf hg]
  exact le_add_of_nonneg_left (fenchelYoungGap_nonneg hf _ _)

theorem lasso_dual_distance_le (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hy : VectorNorm.linfty ι (B.adjoint y) ≤ r)
    (hp : IsMinOn (lassoObjective B b r) univ p) :
    ‖y - (B p - b)‖ ≤ Real.sqrt (2 * lassoGap B b r w y) := by
  apply Real.le_sqrt_of_sq_le
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (quadratic_le_lassoGap B b hr p hy).trans
    (add_le_add_left (isMinOn_univ_iff.mp hp w) _)

noncomputable def lassoScaledResidual (r : ℝ) (w : EuclideanSpace ℝ ι) : K :=
  (max 1 (VectorNorm.linfty ι (B.adjoint (B w - b)) / r))⁻¹ • (B w - b)

theorem lassoScaledResidual_feasible (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    VectorNorm.linfty ι (B.adjoint (lassoScaledResidual B b r w)) ≤ r := by
  have ht : 0 < max 1 (VectorNorm.linfty ι (B.adjoint (B w - b)) / r) :=
    zero_lt_one.trans_le (le_max_left _ _)
  rw [lassoScaledResidual, map_smul, map_smul_eq_mul,
    Real.norm_of_nonneg (inv_pos.mpr ht).le, inv_mul_le_iff₀ ht, ← div_le_iff₀ hr]
  exact le_max_right _ _

theorem lasso_gap_safe [DecidableEq ι] (hr : 0 < r) (w : EuclideanSpace ℝ ι)
    (hy : VectorNorm.linfty ι (B.adjoint y) ≤ r) (j : ι)
    (hsafe : |⟪B (EuclideanSpace.single j 1), y⟫| + ‖B (EuclideanSpace.single j 1)‖ *
      Real.sqrt (2 * lassoGap B b r w y) < r)
    (hp : IsMinOn (lassoObjective B b r) univ p) : p j = 0 := by
  have h := lasso_dual_distance_le B b hr w hy hp
  let c := B (EuclideanSpace.single j 1)
  have hlt : |⟪c, B p - b⟫| < r := by
    apply lt_of_le_of_lt _ hsafe
    apply sub_le_iff_le_add'.mp
    refine (abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [abs_sub_comm, ← inner_sub_right]
    exact (abs_real_inner_le_norm c _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg c))
  have hu := (mem_convexSubdiff_lassoPenalty_iff hr).mp ((lasso_minimizer_iff B b hr).mp hp) j
  have hstrict : |(-(B.adjoint (B p - b))) j| < r := by
    simpa only [c, ← B.adjoint_inner_right, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.neg_apply, abs_neg] using hlt
  by_contra hne
  have hmul := mul_lt_mul_of_pos_right hstrict (abs_pos.mpr hne)
  rw [← abs_mul, hu.2, abs_of_nonneg (by positivity)] at hmul
  exact lt_irrefl _ hmul

end Optimlib
