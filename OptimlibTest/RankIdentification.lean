import Optimlib

set_option autoImplicit false

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.RankIdentification

abbrev H := EuclideanSpace ℝ (Fin 2 × Fin 3)

private noncomputable def u := EuclideanSpace.basisFun (Fin 2) ℝ 0
private noncomputable def v := EuclideanSpace.basisFun (Fin 3) ℝ 2
private noncomputable def e := frobeniusEquiv (Fin 2) (Fin 3)

noncomputable def atom : H := e.symm (rankOne ℝ u v)

private noncomputable def svd {a : ℝ} (ha : 0 < a) : ThinSVD (e (a • atom)) (Fin 1) where
  left := fun _ => u
  right := fun _ => v
  value := fun _ => a
  left_orthonormal := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.comp
    (fun _ : Fin 1 => 0) (fun _ _ _ => Subsingleton.elim _ _)
  right_orthonormal := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.comp
    (fun _ : Fin 1 => 2) (fun _ _ _ => Subsingleton.elim _ _)
  pos := fun _ => ha
  expansion := by simp [atom]

private theorem polar_atom : operatorPolar (e atom) = e atom := by
  simpa [svd, atom] using (svd zero_lt_one).operatorPolar_eq_sum

private theorem norm_atom : ‖e atom‖ = 1 := by
  rw [atom, ContinuousLinearEquiv.apply_symm_apply, norm_rankOne]
  simp [u, v]

theorem rectangular (a : ℝ) (ha : 0 < a) :
    atom (0, 2) = 1 ∧ matrixRank (a • atom) = 1 ∧ matrixRank (0 : H) = 0 ∧
    IsPartlySmoothAt (nuclearPenalty a) (fixedRank atom) atom := by
  refine ⟨?_, (svd ha).rank_eq_card.trans (Fintype.card_fin _), ?_,
    (isPartlySmoothAt_nuclearNorm atom).const_mul ha⟩
  · rw [← frobeniusEquiv_basisFun]
    change e atom v 0 = 1
    rw [atom, ContinuousLinearEquiv.apply_symm_apply, rankOne_apply, real_inner_self_eq_norm_sq]
    simp [u, v]
  · rw [matrixRank, map_zero]
    change Module.finrank ℝ (LinearMap.range (0 : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))) = 0
    rw [LinearMap.range_zero, finrank_bot]

private theorem atom_subgradient {a : ℝ} (ha : 0 ≤ a) :
    atom ∈ convexSubdiff (nuclearPenalty 1) (a • atom) := by
  unfold nuclearPenalty
  simp only [one_mul, mem_convexSubdiff_nuclearNorm_iff_inner]
  refine ⟨norm_atom.le, ?_⟩
  rw [real_inner_smul_right, nuclearNorm_smul, abs_of_nonneg ha]
  rw [nuclearNorm_eq_inner_operatorPolar atom, show operatorPolar (frobeniusEquiv _ _ atom) =
    frobeniusEquiv _ _ atom from polar_atom, ContinuousLinearEquiv.symm_apply_apply]

private theorem step {a c : ℝ} (ha : 0 ≤ a) (hc : 1 ≤ c) :
    proximalGradientStep (halfSquaredDist (c • atom)) (nuclearPenalty 1) (1 / 2) (a • atom) =
      ((a + c - 1) / 2) • atom := by
  have hg : IsProperFunction (nuclearPenalty 1 : H → EReal) := isProperFunction_coe _
  have hgc : Convex ℝ (realEpigraph (nuclearPenalty 1 : H → EReal)) := by
    unfold nuclearPenalty
    simp only [one_mul]
    exact convex_realEpigraph_coe_iff.mpr convexOn_nuclearNorm
  have hgl : LowerSemicontinuous (nuclearPenalty 1 : H → EReal) := by
    unfold nuclearPenalty
    simp only [one_mul]
    exact (continuous_coe_real_ereal.comp continuous_nuclearNorm).lowerSemicontinuous
  rw [proximalGradientStep, prox_eq_iff hg hgc hgl (by norm_num : (0 : ℝ) < 1 / 2),
    (hasGradientAt_halfSquaredDist _ _).gradient]
  convert atom_subgradient (a := (a + c - 1) / 2) (by linarith) using 1
  module

theorem identifies_after_zero :
    let X := fun k : ℕ => (1 - (1 / 2 : ℝ) ^ k) • atom
    let f := halfSquaredDist ((2 : ℝ) • atom)
    X 0 = 0 ∧ (∀ k, X (k + 1) = proximalGradientStep f (nuclearPenalty 1) (1 / 2) (X k)) ∧
      Tendsto X atTop (𝓝 atom) ∧ ∀ᶠ k in atTop, matrixRank (X k) = 1 := by
  intro X f
  have hl : LipschitzWith 1 (gradient f) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [f, (hasGradientAt_halfSquaredDist _ _).gradient, dist_eq_norm]
  have hs (k : ℕ) : X (k + 1) = proximalGradientStep f (nuclearPenalty 1) (1 / 2) (X k) := by
    have hk : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    unfold X f
    rw [step hk (by norm_num), pow_succ]
    module
  have ht : Tendsto X atTop (𝓝 atom) := by
    simpa only [sub_zero, one_smul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num))).smul_const atom
  have he : -gradient f atom = atom := by
    rw [(hasGradientAt_halfSquaredDist ((2 : ℝ) • atom) atom).gradient]
    module
  refine ⟨by simp [X], hs, ht, ?_⟩
  have hr := proximalGradient_identifies_rank zero_lt_one hl (by norm_num : (0 : ℝ) < 1 / 2)
    hs ht (W := 0) (by rw [he, one_smul, add_zero]; exact polar_atom.symm)
    (by intro _ _; rfl) (by rintro _ ⟨_, rfl⟩; exact Submodule.zero_mem _) (by simp)
  have hr1 := (rectangular 1 zero_lt_one).2.1
  rw [one_smul] at hr1
  exact hr.mono fun _ h => h.trans hr1

theorem threshold_equality :
    let X := fun k : ℕ => (1 / 2 : ℝ) ^ k • atom
    let f := halfSquaredDist atom
    (∀ k, X (k + 1) = proximalGradientStep f (nuclearPenalty 1) (1 / 2) (X k)) ∧
    Tendsto X atTop (𝓝 0) ∧ ‖e (-gradient f 0)‖ = 1 ∧
    -gradient f 0 ∈ convexSubdiff (nuclearPenalty 1) 0 ∧
    -gradient f 0 ∉ intrinsicInterior ℝ (convexSubdiff (nuclearPenalty 1) 0) ∧
    ∀ k, matrixRank (X k) ≠ matrixRank (0 : H) := by
  intro X f
  have he : -gradient f 0 = atom := by simp [f, (hasGradientAt_halfSquaredDist _ _).gradient]
  rw [he]
  refine ⟨?_, ?_, norm_atom, ?_, ?_, ?_⟩
  · intro k
    simpa [f, X, pow_succ, div_eq_mul_inv, mul_comm] using
      (step (a := (1 / 2 : ℝ) ^ k) (by positivity) (le_refl (1 : ℝ))).symm
  · simpa only [zero_smul] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).smul_const atom
  · simpa using atom_subgradient (le_refl (0 : ℝ))
  · intro h
    obtain ⟨W, hw, _, _, hn⟩ := (mem_intrinsicInterior_convexSubdiff_nuclearPenalty_iff
      zero_lt_one).mp h
    rw [map_zero, operatorPolar, ContinuousLinearMap.zero_comp, smul_zero, zero_add] at hw
    exact (show ‖e atom‖ < 1 from hw.symm ▸ hn).ne norm_atom
  · intro k
    obtain ⟨_, hr, hz, _⟩ := rectangular ((1 / 2 : ℝ) ^ k) (by positivity)
    unfold X
    rw [hr, hz]
    decide

#print axioms Optimlib.matrixRank
#print axioms Optimlib.fixedRank
#print axioms Optimlib.exists_fixedRank_chart
#print axioms Optimlib.mem_posTangentConeAt_fixedRank_iff
#print axioms Optimlib.mem_regularNormalConeAt_fixedRank_iff
#print axioms Optimlib.IsPartlySmoothAt.const_mul
#print axioms Optimlib.contDiffAt_nuclearNorm_of_constant_rank
#print axioms Optimlib.vectorSpan_convexSubdiff_nuclearNorm
#print axioms Optimlib.isPartlySmoothAt_nuclearNorm
#print axioms Optimlib.nuclearPenalty
#print axioms Optimlib.mem_intrinsicInterior_convexSubdiff_nuclearPenalty_iff
#print axioms Optimlib.proximalGradient_identifies_rank
#print axioms atom
#print axioms rectangular
#print axioms identifies_after_zero
#print axioms threshold_equality

end Optimlib.Examples.RankIdentification
