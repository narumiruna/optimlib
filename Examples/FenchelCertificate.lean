import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.FenchelCertificate

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]
  (A : H →ₗ[ℝ] EuclideanSpace ℝ ι) (b : H) {r : ℝ}

noncomputable def loss (b x : H) : EReal := ↑(‖x - b‖ ^ 2 / 2 : ℝ)

noncomputable def penalty (r : ℝ) (z : EuclideanSpace ℝ ι) : EReal :=
  ↑(r * VectorNorm.l1 ι z)

noncomputable def objective (r : ℝ) (x : H) : ℝ :=
  ‖x - b‖ ^ 2 / 2 + r * VectorNorm.l1 ι (A x)

private theorem penalty_conjugate (hr : 0 < r) (y : EuclideanSpace ℝ ι) :
    fenchelConjugate (penalty r) y = convexIndicator {u | VectorNorm.linfty ι u ≤ r} y :=
  fenchelConjugate_lassoPenalty hr y

variable [FiniteDimensional ℝ H]

noncomputable def gap (r : ℝ) (x : H) (y : EuclideanSpace ℝ ι) : ℝ :=
  objective A b r x - (⟪A.adjoint y, b⟫ - ‖A.adjoint y‖ ^ 2 / 2)

theorem dual_eq (hr : 0 < r) (y : EuclideanSpace ℝ ι) :
    fenchelDual (loss b) (penalty r) A y = if VectorNorm.linfty ι y ≤ r then
      ↑(⟪A.adjoint y, b⟫ - ‖A.adjoint y‖ ^ 2 / 2 : ℝ) else ⊥ := by
  rw [fenchelDual, penalty_conjugate hr]
  split
  next hy =>
    have h := fenchelConjugate_translate (fun z : H => ↑(‖z‖ ^ 2 / 2 : ℝ)) b (-(A.adjoint y))
    simp only [fenchelConjugate_halfNormSq, norm_neg, inner_neg_left] at h
    rw [convexIndicator_of_mem hy, sub_zero, show fenchelConjugate (loss b) _ = _ from h,
      ← EReal.coe_add, ← EReal.coe_neg]
    congr 1
    ring
  next hy => rw [convexIndicator_of_notMem hy, EReal.sub_top]

theorem dual_feasible_iff (hr : 0 < r) (y : EuclideanSpace ℝ ι) :
    fenchelDual (loss b) (penalty r) A y ≠ ⊥ ↔ VectorNorm.linfty ι y ≤ r := by
  rw [dual_eq A b hr]
  split
  next hy => exact iff_of_true (EReal.coe_ne_bot _) hy
  next hy => exact iff_of_false (not_ne_iff.mpr rfl) hy

theorem gap_eq (hr : 0 < r) (x : H) {y : EuclideanSpace ℝ ι} (hy : VectorNorm.linfty ι y ≤ r) :
    fenchelGap (loss b) (penalty r) A x y = (gap A b r x y : EReal) := by
  rw [fenchelGap, dual_eq A b hr, ite_eq_left hy, loss, penalty, ← EReal.coe_add, ← EReal.coe_sub]
  rfl

theorem gap_eq_top (hr : 0 < r) (x : H) {y : EuclideanSpace ℝ ι} (hy : r < VectorNorm.linfty ι y) :
    fenchelGap (loss b) (penalty r) A x y = ⊤ := by
  rw [fenchelGap, dual_eq A b hr, ite_eq_right hy.not_ge, loss, penalty, ← EReal.coe_add,
    EReal.coe_sub_bot]

omit [FiniteDimensional ℝ H] in
private theorem strong (hr : 0 < r) :
    IsStronglyConvex (fun z => (objective A b r z : EReal)) 1 := by
  rw [isStronglyConvex_coe_iff, strongConvexOn_iff_convex]
  have hc : ConvexOn ℝ univ (fun z => r * VectorNorm.l1 ι (A z)) :=
    ((VectorNorm.l1 ι).toSeminorm.comp A).convexOn.smul hr.le
  apply ((hc.add (convexOn_const (‖b‖ ^ 2 / 2) convex_univ)).sub
    ((innerₗ H b).concaveOn convex_univ)).congr
  intro z _
  change r * VectorNorm.l1 ι (A z) + ‖b‖ ^ 2 / 2 - ⟪b, z⟫ =
    objective A b r z - 1 / 2 * ‖z‖ ^ 2
  rw [objective, norm_sub_sq_real, real_inner_comm b z]
  ring

theorem certificate (hr : 0 < r) (x : H) {y : EuclideanSpace ℝ ι} (hy : VectorNorm.linfty ι y ≤ r) :
    ∃ p, IsMinOn (objective A b r) univ p ∧
      objective A b r x - objective A b r p ≤ gap A b r x y ∧
      ‖x - p‖ ≤ Real.sqrt (2 * gap A b r x y) := by
  have hs := strong A b hr
  have hP := isProperFunction_coe (objective A b r)
  have hc := convex_realEpigraph_coe_iff.mp (hs.convex_realEpigraph hP zero_le_one)
  have hl := (continuous_coe_real_ereal.comp
    (continuousOn_univ.mp (hc.continuousOn isOpen_univ))).lowerSemicontinuous
  obtain ⟨p, hp⟩ := hs.exists_mem_convexSubdiff hP hl zero_lt_one 0
  have hmin := isMinOn_univ_iff.mp ((zero_mem_convexSubdiff_iff hP p).mp hp)
  have hf : IsProperFunction (loss b) := isProperFunction_coe _
  have hg : IsProperFunction (penalty r : EuclideanSpace ℝ ι → EReal) := isProperFunction_coe _
  have he (z : H) : loss b z + penalty r (A z) = (objective A b r z : EReal) :=
    (EReal.coe_add _ _).symm
  refine ⟨p, isMinOn_univ_iff.mpr fun z => EReal.coe_le_coe_iff.mp (hmin z), ?_, ?_⟩
  · have hv := primal_sub_iInf_le_fenchelGap A hf hg x y
    simp only [he, gap_eq A b hr x hy] at hv
    rw [iInf_eq_of_forall_ge_of_forall_gt_exists_lt hmin (fun _ h => ⟨p, h⟩),
      ← EReal.coe_sub, EReal.coe_le_coe_iff] at hv
    exact hv
  · have hd := norm_sub_le_of_fenchelGap_le A hf hg (by simp only [he]; exact hP)
      (by simp only [he]; exact hs) zero_lt_one (p := p) (by simp only [he]; exact hmin)
      (gap_eq A b hr x hy).le
    rwa [div_one] at hd

section Iterates

variable (B : H →L[ℝ] EuclideanSpace ℝ ι) {t : ℝ}

private theorem box_nonempty (hr : 0 < r) :
    {y | VectorNorm.linfty ι y ≤ r}.Nonempty :=
  ⟨0, by simpa using hr.le⟩

private theorem box_closed (ι : Type*) [Fintype ι] (r : ℝ) :
    IsClosed {y | VectorNorm.linfty ι y ≤ r} :=
  isClosed_le (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ)).norm continuous_const

private theorem box_convex (ι : Type*) [Fintype ι] (r : ℝ) :
    Convex ℝ {y | VectorNorm.linfty ι y ≤ r} := by
  simpa using! (VectorNorm.linfty ι).toSeminorm.convexOn.convex_le r

theorem recovery (y : EuclideanSpace ℝ ι) : dualRecovery (loss b) B y = b - B.adjoint y :=
  dualRecovery_halfSquaredDist B b y

theorem projected_step (hr : 0 < r) (ht : 0 < t) (y : EuclideanSpace ℝ ι) :
    dualGradientStep (loss b) (penalty r) B t y =
      metricProjection (box_nonempty hr) (box_closed ι r) (box_convex ι r)
        (y + t • B (b - B.adjoint y)) := by
  rw [dualGradientStep_of_indicator (funext (penalty_conjugate hr)) (box_nonempty hr)
    (box_closed ι r) (box_convex ι r) ht, recovery]

theorem recovery_gap (hr : 0 < r) {y : EuclideanSpace ℝ ι} (hy : VectorNorm.linfty ι y ≤ r) :
    let x := b - B.adjoint y
    gap B.toLinearMap b r x y = r * VectorNorm.l1 ι (B x) - ⟪y, B x⟫ := by
  intro x
  have hd : IsDualGradientData (loss b) (penalty r : EuclideanSpace ℝ ι → EReal) 1 :=
    ⟨isProperFunction_lassoLoss b, lowerSemicontinuous_lassoLoss b, isStronglyConvex_lassoLoss b,
      zero_lt_one, isProperFunction_lassoPenalty ι r, convex_realEpigraph_lassoPenalty ι hr.le,
      lowerSemicontinuous_lassoPenalty ι r⟩
  have h := hd.fenchelGap_dualRecovery B y
  rw [recovery, gap_eq _ _ hr _ hy, fenchelYoungGap, penalty_conjugate hr,
    convexIndicator_of_mem hy, add_zero, penalty, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at h
  exact h

theorem iterate_certificate (hr : 0 < r) (ht : 0 < t) (y₀ : EuclideanSpace ℝ ι) (n : ℕ) :
    let y := (dualGradientStep (loss b) (penalty r) B t)^[n + 1] y₀
    let x := b - B.adjoint y
    let Δ := r * VectorNorm.l1 ι (B x) - ⟪y, B x⟫
    VectorNorm.linfty ι y ≤ r ∧ fenchelGap (loss b) (penalty r) B.toLinearMap x y = ↑Δ ∧
      ∃ p, IsMinOn (objective B.toLinearMap b r) univ p ∧
        objective B.toLinearMap b r x - objective B.toLinearMap b r p ≤ Δ ∧
        ‖x - p‖ ≤ Real.sqrt (2 * Δ) := by
  intro y x Δ
  have hy : VectorNorm.linfty ι y ≤ r := by
    dsimp only [y]
    rw [Function.iterate_succ_apply', projected_step b B hr ht]
    exact metricProjection_mem (box_nonempty hr) (box_closed ι r) (box_convex ι r) _
  have he : gap B.toLinearMap b r x y = Δ := recovery_gap b B hr hy
  rw [← he]
  exact ⟨hy, gap_eq B.toLinearMap b hr x hy, certificate B.toLinearMap b hr x hy⟩

theorem primal_dual_certificate (hr : 0 < r) {τ σ : ℝ} (hτ : 0 < τ) (hσ : 0 < σ)
    {x p : H} {y q : EuclideanSpace ℝ ι}
    (hs : IsPrimalDualStep (loss b) (penalty r) (fun _ => 0) B τ σ x y p q) :
    VectorNorm.linfty ι q ≤ r ∧
      fenchelGap (loss b) (penalty r) B.toLinearMap p q = ↑(gap B.toLinearMap b r p q) ∧
      ∃ z, IsMinOn (objective B.toLinearMap b r) univ z ∧
        objective B.toLinearMap b r p - objective B.toLinearMap b r z ≤ gap B.toLinearMap b r p q ∧
        ‖p - z‖ ≤ Real.sqrt (2 * gap B.toLinearMap b r p q) := by
  have hd := ((isPrimalDualStep_iff (isProperFunction_lassoLoss b)
    (convex_realEpigraph_lassoLoss b) (lowerSemicontinuous_lassoLoss b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr.le)
    (lowerSemicontinuous_lassoPenalty ι r) hτ hσ).mp hs).2.1
  have hq : VectorNorm.linfty ι q ≤ r := by
    by_contra hn
    exact hd ((fenchelConjugate_lassoPenalty hr q).trans (convexIndicator_of_notMem hn))
  exact ⟨hq, gap_eq B.toLinearMap b hr p hq, certificate B.toLinearMap b hr p hq⟩

theorem full_saddle_gap (hr : 0 < r) (x : H) {y : EuclideanSpace ℝ ι}
    (hy : VectorNorm.linfty ι y ≤ r) :
    restrictedSaddleGap (loss b) (penalty r) (fun _ => 0) B univ
      {v | VectorNorm.linfty ι v ≤ r} x y = ↑(gap B.toLinearMap b r x y) := by
  have hy' : y ∈ effectiveDomain (fenchelConjugate (penalty r)) := by
    rw [mem_effectiveDomain, penalty_conjugate hr, convexIndicator_of_mem hy]
    exact EReal.zero_ne_top
  have h := restrictedSaddleGap_eq_fenchelGap (h := fun _ => 0) (A := B)
    (isProperFunction_lassoLoss b) (isProperFunction_lassoPenalty ι r)
    (convex_realEpigraph_lassoPenalty ι hr.le) (lowerSemicontinuous_lassoPenalty ι r)
    (show x ∈ effectiveDomain (lassoLoss b) from EReal.coe_ne_top _) hy'
  have he : effectiveDomain (fenchelConjugate (lassoPenalty r : EuclideanSpace ℝ ι → EReal)) =
      {v | VectorNorm.linfty ι v ≤ r} := by
    rw [funext (fenchelConjugate_lassoPenalty hr), effectiveDomain_convexIndicator]
  rw [he, show effectiveDomain (lassoLoss b) = univ from Set.eq_univ_of_forall fun _ =>
    EReal.coe_ne_top _] at h
  simp only [EReal.coe_zero, add_zero] at h
  exact h.trans (gap_eq B.toLinearMap b hr x hy)

end Iterates

noncomputable def scalar (t : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => t

private theorem scalar_linfty (t : ℝ) : VectorNorm.linfty (Fin 1) (scalar t) = |t| := by
  change ‖fun _ : Fin 1 => t‖ = |t|
  rw [pi_norm_const, Real.norm_eq_abs]

private theorem scalar_l1 (t : ℝ) : VectorNorm.l1 (Fin 1) (scalar t) = |t| := by
  change ∑ _ : Fin 1, |t| = |t|
  simp

theorem scalar_gap (t : ℝ) :
    gap LinearMap.id (scalar 2) 1 (scalar t) (scalar 1) = (t - 2) ^ 2 / 2 + |t| - 3 / 2 := by
  rw [gap, objective, LinearMap.adjoint_id, LinearMap.id_apply, LinearMap.id_apply, scalar_l1]
  simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, scalar, Real.norm_eq_abs]
  ring

theorem sharp_distance :
    let P := objective LinearMap.id (scalar 2) 1
    let Δ := fenchelGap (loss (scalar 2)) (penalty 1) LinearMap.id
    IsMinOn P univ (scalar 1) ∧ Δ (scalar 1) (scalar 1) = 0 ∧
      Δ (scalar 0) (scalar 1) = ↑(1 / 2 : ℝ) ∧
      ‖scalar 0 - scalar 1‖ =
        Real.sqrt (2 * gap LinearMap.id (scalar 2) 1 (scalar 0) (scalar 1)) := by
  intro P Δ
  have hy : VectorNorm.linfty (Fin 1) (scalar 1) ≤ 1 := by norm_num [scalar_linfty]
  obtain ⟨p, hp, _, hd⟩ := certificate LinearMap.id (scalar 2) zero_lt_one (scalar 1) hy
  norm_num [scalar_gap] at hd
  have he : scalar 1 = p := sub_eq_zero.mp hd
  refine ⟨he.symm ▸ hp, ?_, ?_, ?_⟩
  · norm_num [Δ, gap_eq LinearMap.id (scalar 2) zero_lt_one _ hy, scalar_gap]
  · norm_num [Δ, gap_eq LinearMap.id (scalar 2) zero_lt_one _ hy, scalar_gap]
  · rw [scalar_gap]
    norm_num [EuclideanSpace.norm_eq, scalar, Real.norm_eq_abs]

theorem first_step :
    let A := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let y := dualGradientStep (loss (scalar 2)) (penalty 1) A 1 0
    y = scalar 1 ∧ fenchelGap (loss (scalar 2)) (penalty 1) A.toLinearMap
      (dualRecovery (loss (scalar 2)) A y) y = 0 := by
  intro A y
  have hy : y = scalar 1 := by
    dsimp only [y]
    rw [projected_step _ _ zero_lt_one zero_lt_one, map_zero, sub_zero, one_smul, zero_add,
      metricProjection_eq_iff]
    refine ⟨by norm_num [scalar_linfty], ?_⟩
    intro z hz
    have hz' : ‖z.ofLp‖ ≤ 1 := hz
    have h := le_trans (le_abs_self (z 0)) ((pi_norm_le_iff_of_nonneg zero_le_one).mp hz' 0)
    simp [A, PiLp.inner_apply, scalar]
    linarith
  refine ⟨hy, ?_⟩
  rw [hy, recovery, show scalar 2 - A.adjoint (scalar 1) = scalar 1 by
    dsimp only [A]
    rw [ContinuousLinearMap.adjoint_id]
    ext i
    change ((2 : ℝ) - 1) = 1
    norm_num]
  exact sharp_distance.2.1

theorem infeasible_dual (t : ℝ) :
    fenchelGap (loss (scalar 2)) (penalty 1) LinearMap.id (scalar t) (scalar 2) = ⊤ := by
  apply gap_eq_top _ _ zero_lt_one
  norm_num [scalar_linfty]

end Optimlib.Examples.FenchelCertificate

#print axioms Optimlib.Examples.FenchelCertificate.loss
#print axioms Optimlib.Examples.FenchelCertificate.penalty
#print axioms Optimlib.Examples.FenchelCertificate.objective
#print axioms Optimlib.Examples.FenchelCertificate.gap
#print axioms Optimlib.Examples.FenchelCertificate.dual_eq
#print axioms Optimlib.Examples.FenchelCertificate.dual_feasible_iff
#print axioms Optimlib.Examples.FenchelCertificate.gap_eq
#print axioms Optimlib.Examples.FenchelCertificate.gap_eq_top
#print axioms Optimlib.Examples.FenchelCertificate.certificate
#print axioms Optimlib.Examples.FenchelCertificate.recovery
#print axioms Optimlib.Examples.FenchelCertificate.projected_step
#print axioms Optimlib.Examples.FenchelCertificate.recovery_gap
#print axioms Optimlib.Examples.FenchelCertificate.iterate_certificate
#print axioms Optimlib.Examples.FenchelCertificate.primal_dual_certificate
#print axioms Optimlib.Examples.FenchelCertificate.full_saddle_gap
#print axioms Optimlib.Examples.FenchelCertificate.first_step
#print axioms Optimlib.Examples.FenchelCertificate.scalar
#print axioms Optimlib.Examples.FenchelCertificate.scalar_gap
#print axioms Optimlib.Examples.FenchelCertificate.sharp_distance
#print axioms Optimlib.Examples.FenchelCertificate.infeasible_dual
