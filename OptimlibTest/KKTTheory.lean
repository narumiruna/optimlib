import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

open NLP

theorem qp_opposing_inequalities :
    let a : Bool → ℝ := fun i => if i then 1 else -1
    let d : Empty → ℝ := 0
    (¬ ∃ x, ∀ i, ⟪a i, x⟫ < 0) ∧
      ∃ μ ν, QPCertificate (.id ℝ ℝ) 1 a 0 d 0 0 μ ν := by
  intro a d
  constructor
  · rintro ⟨x, hx⟩
    have h := hx true
    have h' := hx false
    simp [a] at h h'
    exact h.not_ge h'.le
  · apply (mem_minimizers_iff_exists_qpCertificate (fun _ _ => rfl)
      (fun _ => real_inner_self_nonneg)).mp
    refine ⟨by simp [mem_qpFeasible_iff], isMinOn_iff.mpr (fun y hy => ?_)⟩
    rw [mem_qpFeasible_iff] at hy
    have h := hy.1 true
    have h' := hy.1 false
    simp [a] at h h'
    rw [le_antisymm h h']

theorem nonsmooth_inactive_multiplier :
    let g : Unit → ℝ → ℝ := fun _ x => |x| - 1
    let A : ℝ →L[ℝ] EuclideanSpace ℝ Empty := 0
    Mixed.SubgradientKKT (Set.Ici 0) id g A 0 A 0 0 0 0 0 := by
  intro g A
  have hg (i : Unit) : ConvexOn ℝ Set.univ (g i) :=
    (convexOn_norm convex_univ).sub (concaveOn_const _ convex_univ)
  have hri : (intrinsicInterior ℝ (Set.Ici (0 : ℝ))).Nonempty :=
    ⟨1, interior_subset_intrinsicInterior (by simp)⟩
  apply (Mixed.kkt_iff_subgradientKKT (convexOn_id convex_univ) hg (convex_Ici _) hri).mp
  exact ⟨by simp [Mixed.feasibleSet, Mixed.polyhedron, g, A], le_rfl, le_rfl,
    by simp, by simp, by simp [isMinOn_iff, Mixed.lagrangian]⟩

theorem weakly_active_lipschitz :
    let f := fun x : ℝ => x ^ 2
    let g := fun _ : Unit => (id : ℝ → ℝ)
    let h : Empty → ℝ → ℝ := Empty.elim
    HasLipschitzLocalization (KKTSystem f g h) 0 (0, 0, 0) := by
  intro f g h
  have hq : LICQ g h 0 := by
    apply LinearIndependent.of_subsingleton (.inl ⟨(), rfl⟩)
    change gradient (id : ℝ → ℝ) 0 ≠ 0
    simp [gradient_eq_deriv']
  have hk : KKT f g h 0 0 0 := by
    refine ⟨⟨fun _ => le_rfl, fun j => j.elim⟩, fun _ => le_rfl, fun _ => zero_mul _, ?_⟩
    simp [gradient_eq_deriv', f]
  have hf : ContDiffAt ℝ 2 f 0 := contDiffAt_id.pow 2
  refine hq.strong_regularity hk hf (fun _ => contDiffAt_id) (fun j => j.elim) ?_
  intro d _ _ hd
  rw [lagrangianHessian_apply hf (fun _ => contDiffAt_id) (fun j => j.elim)]
  have he : directionalSecond f 0 d = (2 : ℝ) * d ^ 2 := by
    rw [← iteratedDeriv_two_line hf]
    simp [f, mul_pow]
  simpa [he] using mul_pos zero_lt_two (sq_pos_of_ne_zero hd)

end Optimlib.Examples

#print axioms Optimlib.NLP.FritzJohn
#print axioms Optimlib.NLP.KKT.fritzJohn
#print axioms Optimlib.NLP.FritzJohn.kkt
#print axioms Optimlib.NLP.MFCQ.eq_zero_of_homogeneous
#print axioms Optimlib.NLP.FritzJohn.objective_pos
#print axioms Optimlib.NLP.mfcq_iff_no_abnormal
#print axioms Optimlib.NLP.exists_fritzJohn
#print axioms Optimlib.NLP.ACQ
#print axioms Optimlib.NLP.GCQ
#print axioms Optimlib.NLP.ACQ.gcq
#print axioms Optimlib.NLP.MFCQ.acq
#print axioms Optimlib.NLP.GCQ.exists_kkt
#print axioms Optimlib.NLP.multiplierMap
#print axioms Optimlib.NLP.multiplierMap_apply
#print axioms Optimlib.NLP.multiplierSet
#print axioms Optimlib.NLP.mem_multiplierSet_iff
#print axioms Optimlib.NLP.isClosed_multiplierSet
#print axioms Optimlib.NLP.convex_multiplierSet
#print axioms Optimlib.NLP.MFCQ.isBounded_multiplierSet
#print axioms Optimlib.NLP.MFCQ.isCompact_multiplierSet
#print axioms Optimlib.NLP.mfcq_of_nonempty_bounded_multiplierSet
#print axioms Optimlib.NLP.mfcq_iff_nonempty_bounded_multiplierSet
#print axioms Optimlib.NLP.LICQ.multiplierSet_eq_singleton
#print axioms Optimlib.acq_qpFeasible
#print axioms Optimlib.exists_qpCertificate_of_localMin
#print axioms Optimlib.mem_minimizers_iff_exists_qpCertificate
#print axioms Optimlib.tendsto_parabolic_quotient
#print axioms Optimlib.NLP.lagrangianHessian_apply
#print axioms Optimlib.NLP.MFCQ.exists_kkt_nonneg_of_critical
#print axioms Optimlib.NLP.continuous_lagrangianHessian_multipliers
#print axioms Optimlib.NLP.MFCQ.exists_max_lagrangianHessian_nonneg
#print axioms Optimlib.convexSubdiff_coe_add_weighted_sum
#print axioms Optimlib.Mixed.convexSubdiff_lagrangian
#print axioms Optimlib.Mixed.SubgradientKKT
#print axioms Optimlib.Mixed.kkt_iff_subgradientKKT
#print axioms Optimlib.Mixed.mem_minimizers_iff_exists_subgradientKKT
#print axioms Optimlib.NLP.AKKT
#print axioms Optimlib.NLP.KKT.akkt
#print axioms Optimlib.NLP.akkt_of_localMin
#print axioms Optimlib.NLP.AKKT.exists_fritzJohn
#print axioms Optimlib.NLP.AKKT.exists_kkt
#print axioms Optimlib.HasLipschitzLocalization
#print axioms Optimlib.HasLipschitzLocalization.congr
#print axioms Optimlib.HasLipschitzLocalization.restrict
#print axioms Optimlib.lipschitzLocalization_of_strict_remainder
#print axioms Optimlib.LinearizedKKT
#print axioms Optimlib.exists_lipschitz_linearizedKKT
#print axioms Optimlib.contDiffAt_sqpResidual
#print axioms Optimlib.exists_contDiff_kkt_response
#print axioms Optimlib.ConeKKT
#print axioms Optimlib.lipschitzLocalization_coneKKT
#print axioms Optimlib.lipschitzLocalization_sqpKKT
#print axioms Optimlib.PerturbedKKT
#print axioms Optimlib.robinson_strong_regularity
#print axioms Optimlib.lipschitzLocalization_perturbedKKT
#print axioms Optimlib.exists_contDiff_perturbedKKT
#print axioms Optimlib.NLP.StrongSOSC
#print axioms Optimlib.NLP.KKTSystem
#print axioms Optimlib.NLP.kktSystem_zero_iff
#print axioms Optimlib.NLP.LICQ.strong_regularity
#print axioms Optimlib.Examples.qp_opposing_inequalities
#print axioms Optimlib.Examples.nonsmooth_inactive_multiplier
#print axioms Optimlib.Examples.weakly_active_lipschitz
