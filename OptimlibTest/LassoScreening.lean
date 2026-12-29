import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.LassoScreening

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [FiniteDimensional ℝ K] (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r : ℝ}

theorem zero_residual (w : EuclideanSpace ℝ ι) :
    lassoScaledResidual B (B w) r w = 0 ∧ lassoScaledGap B (B w) r w = r * VectorNorm.l1 ι w := by
  simp [lassoScaledGap, lassoScaledResidual, lassoGap, lassoObjective]

theorem zero_column [DecidableEq ι] (hr : 0 < r) (w : EuclideanSpace ℝ ι) (j : ι)
    (hj : B (EuclideanSpace.single j 1) = 0) :
    lassoScreeningScore B b r w j = 0 ∧ j ∈ lassoScreened B b r w ∧
      ∀ p, IsMinOn (lassoObjective B b r) univ p → p j = 0 := by
  have h : lassoScreeningScore B b r w j = 0 := by simp [lassoScreeningScore, hj]
  have hs : j ∈ lassoScreened B b r w := h.trans_lt hr
  exact ⟨h, hs, fun _ hp => eq_zero_of_mem_lassoScreened B b hr w hp j hs⟩

theorem zero_design [DecidableEq ι] (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    let Z : EuclideanSpace ℝ ι →L[ℝ] K := 0
    let P := lassoObjective Z b r
    IsMinOn P univ 0 ∧ lassoScaledGap Z b r w = P w - P 0 ∧
      lassoScaledGap Z b r w ≤ 2 * (P w - P 0) + 2 * ‖b‖ * Real.sqrt (2 * (P w - P 0)) ∧
      lassoScreened Z b r w = univ := by
  intro Z P
  have hp : IsMinOn P univ 0 := by
    rw [lasso_minimizer_iff Z b hr, mem_convexSubdiff_lassoPenalty_iff hr]
    simp [Z, hr.le]
  refine ⟨hp, ?_, ?_, eq_univ_of_forall fun j => (zero_column Z b hr w j rfl).2.1⟩
  · simp [Z, P, lassoScaledGap, lassoScaledResidual, lassoGap, lassoObjective]
    ring
  · simpa [Z, P, one_add_one_eq_two] using lassoScaledGap_le Z b hr w hp

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def A : Plane →L[ℝ] ℝ := EuclideanSpace.proj 0 + EuclideanSpace.proj 1

private theorem A_apply (w : Plane) : A w = w 0 + w 1 := rfl

private theorem column (i : Fin 2) : A (EuclideanSpace.single i 1) = 1 := by
  fin_cases i <;> norm_num [A_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem adjoint_apply (s : ℝ) (i : Fin 2) : A.adjoint s i = s := by
  simpa only [column, Real.inner_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
    using A.adjoint_inner_right (EuclideanSpace.single i 1) s

private theorem linfty_adjoint (s : ℝ) : VectorNorm.linfty (Fin 2) (A.adjoint s) = |s| := by
  change ‖(A.adjoint s).ofLp‖ = |s|
  rw [funext (adjoint_apply s), pi_norm_const, Real.norm_eq_abs]

private theorem optimal (i : Fin 2) :
    IsMinOn (lassoObjective A 2 1) univ (EuclideanSpace.single i 1) := by
  rw [lasso_minimizer_iff A 2 zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one, column]
  intro j
  rw [PiLp.neg_apply, adjoint_apply, EuclideanSpace.single, PiLp.single_apply]
  split <;> norm_num

theorem infeasible_residual :
    let p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e := lassoObjective A 2 1 0 - lassoObjective A 2 1 p
    let C := 1 + ‖A‖ * 2
    1 < VectorNorm.linfty (Fin 2) (A.adjoint (A 0 - 2)) ∧
      lassoScaledResidual A 2 1 0 = -1 ∧ lassoScaledGap A 2 1 0 = 1 / 2 ∧
      e = 1 / 2 ∧ lassoScaledGap A 2 1 0 ≤ (1 + C ^ 2) * e + 4 * C * Real.sqrt (2 * e) := by
  intro p e C
  have hy : lassoScaledResidual A 2 1 0 = -1 := by
    norm_num [lassoScaledResidual, linfty_adjoint, max_def]
  refine ⟨by norm_num [linfty_adjoint], hy, ?_, ?_, ?_⟩
  · norm_num [lassoScaledGap, hy, lassoGap, lassoObjective, Real.inner_apply, Real.norm_eq_abs]
  · have h₁ : VectorNorm.l1 (Fin 2) p = 1 := by
      change (∑ i, |p i|) = 1
      norm_num [p, Fin.sum_univ_two, EuclideanSpace.single, PiLp.single_apply]
    unfold e lassoObjective
    rw [h₁]
    norm_num [p, column, Real.norm_eq_abs]
  · simpa [e, p, C, Real.norm_eq_abs, show (2 : ℝ) * 2 = 4 by norm_num] using
      lassoScaledGap_le A 2 zero_lt_one 0 (optimal 0)

theorem screen_all_before_optimality :
    let w : Plane := !₂[1 / 8, 0]
    let P := lassoObjective A 0 1
    VectorNorm.linfty (Fin 2) (A.adjoint (A w - 0)) < 1 ∧
      lassoScaledResidual A 0 1 w = A w - 0 ∧ lassoScaledGap A 0 1 w = 9 / 64 ∧
      lassoScaledGap A 0 1 w ≤ 2 * (P w - P 0) ∧ ¬ IsMinOn P univ w ∧
      lassoScreened A 0 1 w = univ ∧ optimalValue P {0} = optimalValue P univ ∧
      minimizers P {0} = minimizers P univ := by
  intro w P
  have hp : IsMinOn P univ 0 := by
    rw [lasso_minimizer_iff A 0 zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    simp
  have hn : VectorNorm.linfty (Fin 2) (A.adjoint (A w - 0)) < 1 := by
    norm_num [w, A_apply, linfty_adjoint]
  have hy : lassoScaledResidual A 0 1 w = A w - 0 := by
    rw [lassoScaledResidual, div_one, max_eq_left hn.le, inv_one, one_smul]
  have hg : lassoScaledGap A 0 1 w = 9 / 64 := by
    have h₁ : VectorNorm.l1 (Fin 2) w = 1 / 8 := by
      change (∑ i, |w i|) = 1 / 8
      norm_num [w, Fin.sum_univ_two]
    rw [lassoScaledGap, hy, lassoGap, lassoObjective, h₁]
    norm_num [w, A_apply, Real.norm_eq_abs]
  have hs : lassoScreened A 0 1 w = univ := by
    apply eq_univ_of_forall
    intro i
    change lassoScreeningScore A 0 1 w i < 1
    rw [lassoScreeningScore, column, norm_one, one_mul, hg, hy, Real.inner_apply, one_mul]
    have h : Real.sqrt (2 * (9 / 64)) < 7 / 8 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    norm_num [w, A_apply] at h ⊢
    linarith only [h]
  have hS : {p : Plane | ∀ j ∈ lassoScreened A 0 1 w, p j = 0} = {0} := by
    ext p
    simp only [hs, mem_ofPred_eq, mem_univ, forall_const, mem_singleton_iff]
    exact ⟨fun h => by ext j; exact h j, fun h => by simp [h]⟩
  have he := lassoScreened_restriction A 0 zero_lt_one w
  dsimp only at he
  rw [hS] at he
  refine ⟨hn, hy, hg, ?_, ?_, hs, he⟩
  · simpa [P, one_add_one_eq_two] using lassoScaledGap_le A 0 zero_lt_one w hp
  · intro hw
    have h := eq_zero_of_mem_lassoScreened A 0 zero_lt_one w hw 0 (by rw [hs]; trivial)
    norm_num [w] at h

theorem equality_not_safe :
    let p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    IsMinOn (lassoObjective A 2 1) univ p ∧ lassoScaledGap A 2 1 p = 0 ∧
      lassoScreeningScore A 2 1 p 0 = 1 ∧ p 0 ≠ 0 ∧
      ¬ (lassoScreeningScore A 2 1 p 0 ≤ 1 →
        ∀ q, IsMinOn (lassoObjective A 2 1) univ q → q 0 = 0) := by
  intro p
  have hg : lassoScaledGap A 2 1 p = 0 := by
    refine le_antisymm ?_ (lassoScaledGap_nonneg A 2 zero_lt_one p)
    simpa [p] using lassoScaledGap_le A 2 zero_lt_one p (optimal 0)
  have hs : lassoScreeningScore A 2 1 p 0 = 1 := by
    have hl := le_lassoScreeningScore A 2 zero_lt_one p (optimal 0) 0
    have hu := lassoScreeningScore_le A 2 zero_lt_one p (optimal 0) 0
    norm_num [hg, column, Real.inner_apply] at hl hu
    exact le_antisymm hu hl
  have hn : p 0 ≠ 0 := by simp [p]
  exact ⟨optimal 0, hg, hs, hn, fun h => hn (h hs.le p (optimal 0))⟩

private abbrev Line := EuclideanSpace ℝ (Fin 1)

theorem saturated_zero :
    let I := ContinuousLinearMap.id ℝ Line
    let b : Line := !₂[1]
    let P := lassoObjective I b 1
    IsMinOn P univ 0 ∧ (∀ p, IsMinOn P univ p → p 0 = 0) ∧
      |⟪I (EuclideanSpace.single 0 1), I 0 - b⟫| = 1 ∧
      ∀ w, 0 ∉ lassoScreened I b 1 w := by
  intro I b P
  have hp : IsMinOn P univ 0 := by
    rw [lasso_minimizer_iff I b zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro i
    fin_cases i
    norm_num [I, ContinuousLinearMap.adjoint_id, b]
  have hsat : |⟪I (EuclideanSpace.single 0 1), I 0 - b⟫| = 1 := by
    norm_num [I, b, EuclideanSpace.inner_single_left]
  refine ⟨hp, fun p h => ?_, hsat, fun w hw => ?_⟩
  · have hd := (lasso_dual_optimal_iff I b zero_lt_one hp).mp
      ((lasso_dual_optimal_iff I b zero_lt_one h).mpr rfl)
    have he : p = 0 := sub_left_inj.mp hd
    simp [he]
  · exact (hsat.ge.trans (le_lassoScreeningScore I b zero_lt_one w hp 0)).not_gt hw

theorem eventual_strict_subset (x : ℕ → Plane) :
    let I := ContinuousLinearMap.id ℝ Plane
    let b : Plane := !₂[2, 1 / 4]
    let p : Plane := !₂[1, 0]
    let P := lassoObjective I b 1
    Tendsto (fun k => P (x k) - P p) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop, lassoScreened I b 1 (x k) = {1} ∧
        lassoScaledGap I b 1 (x k) < ε ∧ P (x k) - P p < ε := by
  intro I b p P hx ε hε
  have hp : IsMinOn P univ p := by
    rw [lasso_minimizer_iff I b zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro i
    fin_cases i <;> norm_num [I, ContinuousLinearMap.adjoint_id, p, b]
  filter_upwards [eventually_lassoScreened_eq I b zero_lt_one hp hx,
    eventually_lassoScaledGap_lt I b zero_lt_one hp hx hε] with k hs hg
  refine ⟨?_, hg, (lassoObjective_sub_le_lassoScaledGap I b zero_lt_one (x k) p).trans_lt hg⟩
  rw [hs]
  ext i
  fin_cases i <;> norm_num [I, p, b, EuclideanSpace.inner_single_left]

theorem alternating_minimizers :
    let p := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let q := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let x := fun k : ℕ => if k % 2 = 0 then p else q
    (∀ k, IsMinOn (lassoObjective A 2 1) univ (x k)) ∧
      (¬ ∃ z, Tendsto x atTop (𝓝 z)) ∧ Tendsto (fun k => lassoScaledGap A 2 1 (x k)) atTop (𝓝 0) ∧
      (∀ ε > 0, ∀ᶠ k in atTop, lassoScaledGap A 2 1 (x k) < ε) ∧
      ∀ᶠ k in atTop, lassoScreened A 2 1 (x k) = ∅ := by
  intro p q x
  have hx (k : ℕ) : IsMinOn (lassoObjective A 2 1) univ (x k) := by
    unfold x
    split
    · exact optimal 0
    · exact optimal 1
  have he : Tendsto (fun k => lassoObjective A 2 1 (x k) - lassoObjective A 2 1 p) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => Eq.symm (sub_eq_zero.mpr ?_))
    exact eq_of_mem_minimizers ⟨mem_univ _, hx k⟩ ⟨mem_univ _, optimal 0⟩
  refine ⟨hx, ?_, tendsto_lassoScaledGap A 2 zero_lt_one (optimal 0) he,
    fun _ hε => eventually_lassoScaledGap_lt A 2 zero_lt_one (optimal 0) he hε, ?_⟩
  · rintro ⟨z, hz⟩
    have h₀ : Tendsto (fun k : ℕ => 2 * k) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
    have h₁ : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
      tendsto_atTop_mono (fun k => by dsimp; omega) tendsto_id
    have hp : z = p := tendsto_nhds_unique_of_eventuallyEq (hz.comp h₀) tendsto_const_nhds
      (Eventually.of_forall fun k => by simp [x])
    have hq : z = q := tendsto_nhds_unique_of_eventuallyEq (hz.comp h₁) tendsto_const_nhds
      (Eventually.of_forall fun k => by simp [x, Nat.add_mod])
    have h := congrArg (fun v : Plane => v 0) (hp.symm.trans hq)
    norm_num [p, q, EuclideanSpace.single, PiLp.single_apply] at h
  · filter_upwards [eventually_lassoScreened_eq A 2 zero_lt_one (optimal 0) he] with k hk
    rw [hk]
    ext i
    norm_num [column, Real.inner_apply]

end Optimlib.Examples.LassoScreening

#print axioms Optimlib.lassoScaledGap
#print axioms Optimlib.lassoScaledGap_nonneg
#print axioms Optimlib.lassoObjective_sub_le_lassoScaledGap
#print axioms Optimlib.lasso_residual_sub_le
#print axioms Optimlib.lasso_optimal_residual_norm_le
#print axioms Optimlib.lassoScaledResidual_sub_le
#print axioms Optimlib.lassoScaledGap_le
#print axioms Optimlib.tendsto_lassoScaledGap
#print axioms Optimlib.eventually_lassoScaledGap_lt
#print axioms Optimlib.lassoScreeningScore
#print axioms Optimlib.lassoScreened
#print axioms Optimlib.eq_zero_of_mem_lassoScreened
#print axioms Optimlib.lassoScreened_restriction
#print axioms Optimlib.le_lassoScreeningScore
#print axioms Optimlib.lassoScreeningScore_le
#print axioms Optimlib.eventually_lassoScreened_eq
#print axioms Optimlib.Examples.LassoScreening.zero_residual
#print axioms Optimlib.Examples.LassoScreening.zero_column
#print axioms Optimlib.Examples.LassoScreening.zero_design
#print axioms Optimlib.Examples.LassoScreening.infeasible_residual
#print axioms Optimlib.Examples.LassoScreening.screen_all_before_optimality
#print axioms Optimlib.Examples.LassoScreening.equality_not_safe
#print axioms Optimlib.Examples.LassoScreening.saturated_zero
#print axioms Optimlib.Examples.LassoScreening.eventual_strict_subset
#print axioms Optimlib.Examples.LassoScreening.alternating_minimizers
