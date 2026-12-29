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
    fenchelConjugate (penalty r) y = convexIndicator {u | VectorNorm.linfty ι u ≤ r} y := by
  have he : (penalty r : EuclideanSpace ℝ ι → EReal) =
      fun z => (VectorNorm.l1 ι (r • z) : EReal) := by
    funext z
    rw [penalty, map_smul_eq_mul, Real.norm_of_nonneg hr.le]
  rw [he, fenchelConjugate_comp_smul (fun z => (VectorNorm.l1 ι z : EReal)) hr.ne',
    fenchelConjugate_vectorNorm, dualNorm_l1]
  have h : VectorNorm.linfty ι (r⁻¹ • y) ≤ 1 ↔ VectorNorm.linfty ι y ≤ r := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_le_iff₀ hr, mul_one]
  by_cases hy : VectorNorm.linfty ι y ≤ r
  · rw [convexIndicator_of_mem (h.mpr hy), convexIndicator_of_mem hy]
  · rw [convexIndicator_of_notMem (mt h.mp hy), convexIndicator_of_notMem hy]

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
#print axioms Optimlib.Examples.FenchelCertificate.scalar
#print axioms Optimlib.Examples.FenchelCertificate.scalar_gap
#print axioms Optimlib.Examples.FenchelCertificate.sharp_distance
#print axioms Optimlib.Examples.FenchelCertificate.infeasible_dual
