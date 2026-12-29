/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Generalized derivatives of linear maps and a continuous cusp
-/

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib.Examples.GeneralizedJacobian

theorem linear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (A : E →L[ℝ] F) (x : E) :
    bJacobian A x = {A} ∧ clarkeJacobian A x = {A} := by
  have h : bJacobian A x = {A} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨mem_bJacobian_of_hasFDerivAt A.hasFDerivAt, ?_⟩
    intro V hV
    obtain ⟨u, _, _, hv⟩ := mem_bJacobian_iff.mp hV
    simp only [A.hasFDerivAt.fderiv] at hv
    exact tendsto_nhds_unique hv tendsto_const_nhds
  exact ⟨h, by rw [clarkeJacobian, h, convexHull_singleton]⟩

/-- A continuous map for which the norms of all nearby derivatives diverge. -/
noncomputable def cusp (x : ℝ) : ℝ × ℝ := (√x, √(-x))

theorem continuous_cusp : Continuous cusp :=
  Real.continuous_sqrt.prodMk (Real.continuous_sqrt.comp continuous_neg)

theorem inverse_identity (x : ℝ) : (cusp x).1 ^ 2 - (cusp x).2 ^ 2 = x := by
  rcases le_total 0 x with h | h
  · simp [cusp, Real.sq_sqrt h, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h)]
  · simp [cusp, Real.sq_sqrt (neg_nonneg.mpr h), Real.sqrt_eq_zero_of_nonpos h]

theorem derivative_identity {x : ℝ} (h : DifferentiableAt ℝ cusp x) :
    2 * (cusp x).1 * (fderiv ℝ cusp x 1).1 - 2 * (cusp x).2 * (fderiv ℝ cusp x 1).2 = 1 := by
  have h₁ : HasDerivAt (fun r => (cusp r).1) (fderiv ℝ cusp x 1).1 x :=
    h.hasFDerivAt.fst.hasDerivAt
  have h₂ : HasDerivAt (fun r => (cusp r).2) (fderiv ℝ cusp x 1).2 x :=
    h.hasFDerivAt.snd.hasDerivAt
  have hd := (h₁.pow 2).sub (h₂.pow 2)
  have hi : (fun r => (cusp r).1) ^ 2 - (fun r => (cusp r).2) ^ 2 = id :=
    funext inverse_identity
  rw [hi] at hd
  simpa using hd.unique (hasDerivAt_id x)

/-- A default derivative of zero at a nondifferentiable point is not a limit. -/
theorem no_derivative_limit :
    fderiv ℝ cusp 0 = 0 ∧ bJacobian cusp 0 = ∅ ∧ clarkeJacobian cusp 0 = ∅ := by
  have h : bJacobian cusp 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun V hV => ?_
    obtain ⟨u, hd, hu, hv⟩ := mem_bJacobian_iff.mp hV
    have hc := (continuous_cusp.tendsto 0).comp hu
    have ha : Tendsto (fun n => fderiv ℝ cusp (u n) 1) atTop (𝓝 (V 1)) :=
      (show Continuous (fun A : ℝ →L[ℝ] (ℝ × ℝ) => A 1) by fun_prop).continuousAt.tendsto.comp hv
    have ht := (((tendsto_const_nhds (x := (2 : ℝ))).mul hc.fst_nhds).mul ha.fst_nhds).sub
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hc.snd_nhds).mul ha.snd_nhds)
    have he := tendsto_nhds_unique ht
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun n => (derivative_identity (hd n)).symm)
    norm_num [cusp] at he
  refine ⟨fderiv_zero_of_not_differentiableAt ?_, h, by simp [clarkeJacobian, h]⟩
  intro hd
  exact (show fderiv ℝ cusp 0 ∉ bJacobian cusp 0 by simp [h]) (fderiv_mem_bJacobian hd)

end Optimlib.Examples.GeneralizedJacobian

#print axioms Optimlib.bJacobian
#print axioms Optimlib.clarkeJacobian
#print axioms Optimlib.mem_bJacobian_iff
#print axioms Optimlib.mem_bJacobian_of_hasFDerivAt
#print axioms Optimlib.fderiv_mem_bJacobian
#print axioms Optimlib.bJacobian_subset_clarkeJacobian
#print axioms Optimlib.convex_clarkeJacobian
#print axioms Optimlib.mem_bJacobian_of_tendsto
#print axioms Optimlib.outerSemicontinuousAt_bJacobian
#print axioms Optimlib.isClosed_setValuedGraph_bJacobian
#print axioms Optimlib.isClosed_bJacobian
#print axioms Optimlib.bJacobian_subset_of_eventually
#print axioms Optimlib.clarkeJacobian_subset_of_eventually
#print axioms Optimlib.bJacobian_norm_le
#print axioms Optimlib.clarkeJacobian_norm_le
#print axioms Optimlib.eventually_bJacobian_norm_le
#print axioms Optimlib.eventually_clarkeJacobian_norm_le
#print axioms Optimlib.mem_closure_differentiableAt_of_lipschitzOnWith
#print axioms Optimlib.bJacobian_nonempty
#print axioms Optimlib.clarkeJacobian_nonempty
#print axioms Optimlib.isCompact_bJacobian
#print axioms Optimlib.mem_clarkeJacobian_iff
#print axioms Optimlib.mem_clarkeJacobian_of_tendsto
#print axioms Optimlib.outerSemicontinuousAt_clarkeJacobian
#print axioms Optimlib.isClosed_setValuedGraph_clarkeJacobian
#print axioms Optimlib.isCompact_clarkeJacobian
#print axioms Optimlib.upperHemicontinuousAt_bJacobian
#print axioms Optimlib.upperHemicontinuousAt_clarkeJacobian
#print axioms Optimlib.Examples.GeneralizedJacobian.linear
#print axioms Optimlib.Examples.GeneralizedJacobian.cusp
#print axioms Optimlib.Examples.GeneralizedJacobian.continuous_cusp
#print axioms Optimlib.Examples.GeneralizedJacobian.inverse_identity
#print axioms Optimlib.Examples.GeneralizedJacobian.derivative_identity
#print axioms Optimlib.Examples.GeneralizedJacobian.no_derivative_limit
