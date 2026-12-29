import Optimlib

set_option autoImplicit false

open Filter InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.MatrixCompletion

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D X : EuclideanSpace ℝ (ι × κ))

theorem empty_mask :
    ‖observationMask (∅ : Finset (ι × κ))‖ = 0 ∧ matrixCompletionSmooth ∅ D X = 0 ∧
    gradient (matrixCompletionSmooth ∅ D) X = 0 ∧
    proximalGradientStep (matrixCompletionSmooth ∅ D) (nuclearPenalty 1) 1 X =
      singularValueThreshold 1 X := by
  have hz : observationMask (∅ : Finset (ι × κ)) = 0 :=
    ContinuousLinearMap.ext observationMask_empty
  simp [matrixCompletionSmooth, hz, gradient_matrixCompletionSmooth,
    matrixCompletionStep_one _ _ zero_lt_one]

theorem full_mask {r : ℝ} (hr : 0 < r) :
    matrixCompletionSmooth Finset.univ D X = ‖X - D‖ ^ 2 / 2 ∧
    gradient (matrixCompletionSmooth Finset.univ D) X = X - D ∧
    proximalGradientStep (matrixCompletionSmooth Finset.univ D) (nuclearPenalty r) 1 X =
      singularValueThreshold r D ∧
    IsMinOn (matrixCompletionObjective Finset.univ D r) Set.univ
      (singularValueThreshold r D) := by
  have hs := matrixCompletion_full_step_minimizer D hr X
  simp only [matrixCompletionStep_one _ _ hr, observationMask_univ, sub_self, add_zero] at hs ⊢
  exact ⟨by rw [matrixCompletionSmooth, observationMask_univ],
    by rw [gradient_matrixCompletionSmooth, observationMask_univ], trivial, hs⟩

end

section

private abbrev Square := EuclideanSpace ℝ (Fin 2 × Fin 2)
private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private noncomputable def E := frobeniusEquiv (Fin 2) (Fin 2)
private noncomputable def I : Square := WithLp.toLp 2 (fun p => if p.1 = p.2 then 1 else 0)
private noncomputable def J : Square := WithLp.toLp 2 (fun _ => 1)
private def diag : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 1)}

private theorem id_matrix : E I = ContinuousLinearMap.id ℝ Plane := by
  ext v i
  simp [E, I, frobeniusEquiv_apply]

private theorem ones_matrix : J = E.symm (rankOne ℝ (WithLp.toLp 2 (fun _ => 1) : Plane)
    (WithLp.toLp 2 (fun _ => 1) : Plane)) := by
  apply E.injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  ext v i
  simp [E, J, frobeniusEquiv_apply, rankOne_apply, PiLp.inner_apply]

private theorem id_dominates (Z : Square) (hz : ‖E Z‖ ≤ 1) (v : Plane) :
    ⟪E Z v, v⟫ ≤ ⟪E I v, v⟫ := by
  rw [id_matrix, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, sq]
  refine (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans ?_)
  exact mul_le_mul_of_nonneg_right (by simpa using (E Z).le_of_opNorm_le hz v) (norm_nonneg _)

private theorem common_certificate (X : Square) (hx : -observationMask diag (X - (2 : ℝ) • I) = I)
    (hmax : ∀ Z, ‖E Z‖ ≤ 1 → ⟪Z, X⟫ ≤ ⟪I, X⟫) :
    IsMinOn (matrixCompletionObjective diag ((2 : ℝ) • I) 1) Set.univ X := by
  have hi : ‖E I‖ ≤ 1 := by rw [id_matrix]; exact ContinuousLinearMap.norm_id_le
  rw [matrixCompletion_minimizer_iff _ _ zero_lt_one, hx]
  unfold nuclearPenalty
  simp only [one_mul, mem_convexSubdiff_nuclearNorm_iff_inner]
  refine ⟨hi, le_antisymm (inner_le_nuclearNorm hi X) ?_⟩
  rw [nuclearNorm_eq_inner_operatorPolar]
  apply hmax
  rw [E, ContinuousLinearEquiv.apply_symm_apply]
  exact norm_operatorPolar_le_one _

theorem nonunique_diagonal :
    let D := (2 : ℝ) • I
    I ≠ J ∧ -observationMask diag (I - D) = I ∧ -observationMask diag (J - D) = I ∧
    IsMinOn (matrixCompletionObjective diag D 1) Set.univ I ∧
    IsMinOn (matrixCompletionObjective diag D 1) Set.univ J := by
  intro D
  have hi : -observationMask diag (I - D) = I := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [observationMask_apply, diag, D, I]
  have hj : -observationMask diag (J - D) = I := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> norm_num [observationMask_apply, diag, D, I, J]
  refine ⟨?_, hi, hj, common_certificate I hi ?_, common_certificate J hj ?_⟩
  · intro h
    have := congrArg (fun X : Square => X (0, 1)) h
    norm_num [I, J] at this
  · intro Z hz
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    rw [frobenius_inner_eq_sum Z I b, frobenius_inner_eq_sum I I b]
    change ∑ i, ⟪E Z (b i), E I (b i)⟫ ≤ ∑ i, ⟪E I (b i), E I (b i)⟫
    refine Finset.sum_le_sum fun i _ => ?_
    simpa only [id_matrix, ContinuousLinearMap.id_apply] using id_dominates Z hz (b i)
  · intro Z hz
    rw [ones_matrix, E, frobenius_inner_rankOne, frobenius_inner_rankOne]
    exact id_dominates Z hz _

end

private abbrev Rect := EuclideanSpace ℝ (Fin 2 × Fin 3)
private def Ω : Finset (Fin 2 × Fin 3) := {(0, 2)}
private noncomputable def e := frobeniusEquiv (Fin 2) (Fin 3)
private noncomputable def u := EuclideanSpace.basisFun (Fin 2) ℝ 0
private noncomputable def v := EuclideanSpace.basisFun (Fin 3) ℝ 2
private noncomputable def atom : Rect := e.symm (rankOne ℝ u v)

private theorem atom_apply (i : Fin 2) (j : Fin 3) :
    atom (i, j) = if (i, j) = (0, 2) then 1 else 0 := by
  rw [← frobeniusEquiv_basisFun]
  by_cases hj : j = 2 <;> simp [atom, e, rankOne_apply, u, v, EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_single_left, PiLp.single_apply, hj, Ne.symm]

private theorem observed_atom : observationMask Ω atom = atom := by
  ext ⟨i, j⟩
  simp [Ω, observationMask_apply, atom_apply]

theorem unobserved_data (D D' X : Rect) (h : D (0, 2) = D' (0, 2)) :
    observationMask Ω D = observationMask Ω D' ∧
    matrixCompletionSmooth Ω D = matrixCompletionSmooth Ω D' ∧
    gradient (matrixCompletionSmooth Ω D) X = gradient (matrixCompletionSmooth Ω D') X ∧
    proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty 1) 1 X =
      proximalGradientStep (matrixCompletionSmooth Ω D') (nuclearPenalty 1) 1 X := by
  have hm : observationMask Ω D = observationMask Ω D' := by
    ext i
    by_cases hi : i = (0, 2) <;> simp [observationMask_apply, Ω, hi, h]
  exact ⟨hm, matrixCompletionSmooth_congr Ω hm, by rw [matrixCompletionSmooth_congr Ω hm],
    by rw [matrixCompletionSmooth_congr Ω hm]⟩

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

private theorem half_step {a : ℝ} (ha : 0 ≤ a) :
    proximalGradientStep (matrixCompletionSmooth Ω ((2 : ℝ) • atom)) (nuclearPenalty 1)
      (1 / 2) (a • atom) = ((a + 1) / 2) • atom := by
  rw [matrixCompletionStep_eq Ω _ zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2), mul_one,
    map_sub, map_smul, map_smul, observed_atom,
    show a • atom - (1 / 2 : ℝ) • (a • atom - (2 : ℝ) • atom) = ((a + 2) / 2) • atom by module,
    (svd (show 0 < (a + 2) / 2 by linarith)).singularValueThreshold_eq (by norm_num)]
  simp [ThinSVD.threshold, svd, atom, e]
  rw [max_eq_left (by linarith), show (a + 2) / 2 - 2⁻¹ = (a + 1) / 2 by ring]

theorem rectangular_identification :
    let D := (2 : ℝ) • atom
    let X := fun k : ℕ => (1 - (1 / 2 : ℝ) ^ k) • atom
    D (0, 2) = 2 ∧ X 0 = 0 ∧
    (∀ k, X (k + 1) = proximalGradientStep (matrixCompletionSmooth Ω D) (nuclearPenalty 1)
      (1 / 2) (X k)) ∧
    IsMinOn (matrixCompletionObjective Ω D 1) Set.univ atom ∧ Tendsto X atTop (𝓝 atom) ∧
    (∀ k : ℕ, 0 < k → matrixCompletionObjective Ω D 1 (X k) -
      matrixCompletionObjective Ω D 1 atom ≤ 1 / k) ∧
    ∀ᶠ k in atTop, matrixRank (X k) = 1 := by
  intro D X
  have hs (k : ℕ) : X (k + 1) = proximalGradientStep (matrixCompletionSmooth Ω D)
      (nuclearPenalty 1) (1 / 2) (X k) := by
    have hk : 0 ≤ 1 - (1 / 2 : ℝ) ^ k := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
    unfold X D
    rw [half_step hk, pow_succ]
    module
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have ht1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  obtain ⟨P, hp, hx⟩ := matrixCompletion_tendsto Ω D zero_lt_one ht ht1 hs
  have he : P = atom := by
    apply tendsto_nhds_unique hx
    simpa only [sub_zero, one_smul] using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one ht.le (by norm_num))).smul_const atom
  subst P
  refine ⟨by simp [D, atom_apply], by simp [X], hs, hp, hx, ?_, ?_⟩
  · intro k hk
    have hn : ‖atom‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, atom, e, frobenius_inner_rankOne,
        ContinuousLinearEquiv.apply_symm_apply, rankOne_apply, real_inner_self_eq_norm_sq]
      simp [u, v]
    simpa [X, hn] using matrixCompletion_gap_le Ω D zero_lt_one ht ht1 hp hs hk
  · have hu : -observationMask Ω (atom - D) = atom := by
      rw [show D = (2 : ℝ) • atom from rfl, map_sub, map_smul, observed_atom]
      module
    have hpolar : operatorPolar (e atom) = e atom := by
      simpa [svd, atom] using (svd zero_lt_one).operatorPolar_eq_sum
    have hevent := matrixCompletion_identifies_rank Ω D zero_lt_one ht hs hx (W := 0)
      (by rw [hu, one_smul, add_zero]; exact hpolar.symm)
      (by intro _ _; rfl) (by rintro _ ⟨_, rfl⟩; exact Submodule.zero_mem _) (by simp)
    have hr : matrixRank ((1 : ℝ) • atom) = 1 :=
      (svd zero_lt_one).rank_eq_card.trans (Fintype.card_fin _)
    rw [one_smul] at hr
    exact hevent.mono fun _ h => h.trans hr

#print axioms Optimlib.observationMask
#print axioms Optimlib.observationMask_apply
#print axioms Optimlib.observationMask_idempotent
#print axioms Optimlib.adjoint_observationMask
#print axioms Optimlib.norm_observationMask_le_one
#print axioms Optimlib.lipschitzWith_observationMask
#print axioms Optimlib.observationMask_empty
#print axioms Optimlib.observationMask_univ
#print axioms Optimlib.matrixCompletionSmooth
#print axioms Optimlib.matrixCompletionSmooth_congr
#print axioms Optimlib.convexOn_matrixCompletionSmooth
#print axioms Optimlib.hasGradientAt_matrixCompletionSmooth
#print axioms Optimlib.differentiable_matrixCompletionSmooth
#print axioms Optimlib.gradient_matrixCompletionSmooth
#print axioms Optimlib.lipschitzWith_gradient_matrixCompletionSmooth
#print axioms Optimlib.norm_le_nuclearNorm
#print axioms Optimlib.matrixCompletionObjective
#print axioms Optimlib.compositeValue_matrixCompletionSmooth
#print axioms Optimlib.mem_minimizers_matrixCompletionSmooth_iff
#print axioms Optimlib.exists_matrixCompletion_minimizer
#print axioms Optimlib.matrixCompletion_minimizer_iff
#print axioms Optimlib.matrixCompletionStep_eq
#print axioms Optimlib.matrixCompletionStep_one
#print axioms Optimlib.matrixCompletion_full_step_minimizer
#print axioms Optimlib.matrixCompletion_gap_le
#print axioms Optimlib.matrixCompletion_tendsto
#print axioms Optimlib.matrixCompletion_identifies_rank
#print axioms empty_mask
#print axioms full_mask
#print axioms nonunique_diagonal
#print axioms unobserved_data
#print axioms rectangular_identification

end Optimlib.Examples.MatrixCompletion
