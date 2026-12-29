import Optimlib

set_option autoImplicit false

open Set InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.MatrixCompletion

abbrev Space := EuclideanSpace ℝ (Fin 2 × Fin 3)

noncomputable def atom : Space := EuclideanSpace.single (0, 2) 1

def mask : Finset (Fin 2 × Fin 3) := {(0, 2)}

private theorem atom_norm : ‖atom‖ = 1 := by
  simp [atom, EuclideanSpace.single, PiLp.norm_single]

private theorem atom_operator : frobeniusEquiv _ _ atom =
    rankOne ℝ (EuclideanSpace.basisFun (Fin 2) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 2) := by
  ext v i
  simp [frobeniusEquiv_apply, atom, EuclideanSpace.basisFun_apply, rankOne_apply,
    EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.single_apply, Fin.sum_univ_three]

private noncomputable def decomp {a : ℝ} (ha : 0 < a) :
    ThinSVD (frobeniusEquiv _ _ (a • atom)) Unit where
  left := fun _ => EuclideanSpace.basisFun (Fin 2) ℝ 0
  right := fun _ => EuclideanSpace.basisFun (Fin 3) ℝ 2
  value := fun _ => a
  left_orthonormal := (EuclideanSpace.basisFun _ ℝ).orthonormal.comp (fun _ : Unit => 0)
    (Function.injective_of_subsingleton _)
  right_orthonormal := (EuclideanSpace.basisFun _ ℝ).orthonormal.comp (fun _ : Unit => 2)
    (Function.injective_of_subsingleton _)
  pos := fun _ => ha
  expansion := by simp [map_smul, atom_operator]

theorem ray_geometry {a : ℝ} (ha : 0 < a) :
    matrixRank (a • atom) = 1 ∧ atom ∈ convexSubdiff (nuclearPenalty 1) (a • atom) := by
  let h := decomp ha
  constructor
  · rw [matrixRank, h.rank_eq_card, Fintype.card_unit]
  · unfold nuclearPenalty
    simp only [one_mul, mem_convexSubdiff_nuclearNorm_iff_inner]
    rw [atom_operator, norm_rankOne, OrthonormalBasis.norm_eq_one, OrthonormalBasis.norm_eq_one,
      real_inner_smul_right, real_inner_self_eq_norm_sq, atom_norm, h.nuclearNorm_eq_sum]
    simp [h, decomp]

noncomputable abbrev loss := matrixCompletionSmooth mask ((3 : ℝ) • atom)

noncomputable abbrev penalty : Space → EReal := nuclearPenalty 1

private theorem observed : observationMask mask atom = atom := by
  ext i
  simp [observationMask_apply, mask, atom, EuclideanSpace.single, PiLp.single_apply]

theorem indistinguishable :
    ∃ D : Space, D ≠ (3 : ℝ) • atom ∧ observationMask mask D = (3 : ℝ) • atom ∧
      matrixCompletionSmooth mask D = loss := by
  let e : Space := EuclideanSpace.single (1, 0) 1
  have he : e ≠ 0 := norm_ne_zero_iff.mp (by simp [e, EuclideanSpace.single, PiLp.norm_single])
  have h : observationMask mask e = 0 := by
    ext i
    by_cases hi : i = (0, 2)
    · subst i
      norm_num [observationMask_apply, mask, e, EuclideanSpace.single, PiLp.single_apply]
    · simp [observationMask_apply, mask, hi]
  refine ⟨(3 : ℝ) • atom + e, by simpa using he, by simp [map_smul, h, observed],
    matrixCompletionSmooth_congr mask ?_⟩
  simp [h]

private theorem grad_zero : gradient loss 0 = (-3 : ℝ) • atom := by
  simp [loss, gradient_matrixCompletionSmooth, map_smul, observed]

private theorem ray_loss (a : ℝ) : loss (a • atom) = (a - 3) ^ 2 / 2 := by
  rw [loss, matrixCompletionSmooth, ← sub_smul, map_smul, observed, norm_smul,
    atom_norm, mul_one, Real.norm_eq_abs, sq_abs]

private theorem proper : IsProperFunction penalty := isProperFunction_nuclearPenalty _ _ _

private theorem convex : Convex ℝ (realEpigraph penalty) :=
  convex_realEpigraph_nuclearPenalty _ _ zero_le_one

private theorem closed : LowerSemicontinuous penalty := lowerSemicontinuous_nuclearPenalty _ _ _

private theorem diff : Differentiable ℝ loss := differentiable_matrixCompletionSmooth _ _

private theorem lip : LipschitzWith 1 (gradient loss) :=
  lipschitzWith_gradient_matrixCompletionSmooth _ _

private theorem trial {t : ℝ} (ht : 0 < t) :
    proximalGradientStep loss penalty t 0 = (2 * t) • atom := by
  rw [proximalGradientStep, grad_zero, prox_eq_iff proper convex closed ht]
  rw [zero_sub, smul_smul, ← neg_smul, ← sub_smul, show -(t * -3) - 2 * t = t by ring,
    inv_smul_smul₀ ht.ne']
  exact (ray_geometry (by positivity : 0 < 2 * t)).2

private theorem loss_zero : loss 0 = 3 ^ 2 / 2 := by
  simpa using ray_loss 0

private theorem rejects {m : ℝ} (hm : 0 < m) (hlt : m < 1) :
    ¬ ProximalModelAccepts loss penalty 0 m := by
  unfold ProximalModelAccepts
  dsimp only
  rw [trial (by positivity), sub_zero, ray_loss, loss_zero, grad_zero,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, atom_norm, mul_one, Real.norm_eq_abs, sq_abs]
  intro h
  have hpos : 0 < (1 - m) * (2 * (1 / m)) ^ 2 := by
    exact mul_pos (sub_pos.mpr hlt) (by positivity)
  linarith

theorem first_trial :
    ProximalBacktrackingStep loss penalty 2 (1 / 4) 0 2 1 ((2 : ℝ) • atom) := by
  refine ⟨⟨?_, ?_⟩, by norm_num, ?_⟩
  · exact proximalModelAccepts_of_le diff lip (by norm_num)
  · intro j hj
    by_contra! h
    interval_cases j <;> exact rejects (by norm_num) (by norm_num) hj
  · rw [trial (by norm_num)]
    norm_num

theorem unit_step :
    singularValueThreshold 1 ((3 : ℝ) • atom) = (2 : ℝ) • atom ∧
      matrixRank ((2 : ℝ) • atom) = 1 ∧
      -gradient loss ((2 : ℝ) • atom) ∈ convexSubdiff penalty ((2 : ℝ) • atom) := by
  have h := ray_geometry (by norm_num : (0 : ℝ) < 2)
  refine ⟨?_, h.1, ?_⟩
  · have he := trial zero_lt_one
    rw [proximalGradientStep, grad_zero, one_smul, zero_sub, neg_smul, neg_neg,
      penalty, prox_nuclearPenalty zero_lt_one zero_lt_one, one_mul, mul_one] at he
    exact he
  · rw [loss, gradient_matrixCompletionSmooth, ← sub_smul, map_smul, observed]
    norm_num
    exact h.2

theorem optimal : (2 : ℝ) • atom ∈ minimizers (compositeValue loss penalty)
    (effectiveDomain penalty) := by
  rw [loss, penalty, mem_minimizers_matrixCompletionSmooth_iff,
    matrixCompletion_minimizer_iff _ _ zero_lt_one]
  simpa only [loss, penalty, gradient_matrixCompletionSmooth] using unit_step.2.2

theorem ista :
    ∃ (M : ℕ → ℝ) (x : ℕ → Space) (j : ℕ → ℕ), M 0 = 1 / 4 ∧ x 0 = 0 ∧
      ProximalBacktracking loss penalty 2 M x x j ∧
      j 0 = 2 ∧ M 1 = 1 ∧ x 1 = (2 : ℝ) • atom ∧
      ∀ k : ℕ, 0 < k → compositeValue loss penalty (x k) -
        compositeValue loss penalty ((2 : ℝ) • atom) ≤ 4 / (k : ℝ) := by
  obtain ⟨M, x, j, hm, hx, h⟩ := exists_backtrackingISTA (g := penalty) diff lip
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4) 0
  have hs := h.step 0
  rw [hm, hx] at hs
  obtain ⟨hj, hM, hu⟩ := hs.unique first_trial
  refine ⟨M, x, j, hm, hx, h, hj, hM, hu, fun k hk => ?_⟩
  have hb := h.ista_gap_le (convexOn_matrixCompletionSmooth _ _) diff lip
    proper convex closed optimal hk
  refine hb.trans_eq ?_
  norm_num [hm, hx, norm_smul, atom_norm]
  ring

theorem fista :
    ∃ (M : ℕ → ℝ) (x : ℕ → Space) (j : ℕ → ℕ), M 0 = 1 / 4 ∧ x 0 = 0 ∧
      ProximalBacktracking loss penalty 2 M (acceleratedExtrapolate x) x j ∧
      j 0 = 2 ∧ M 1 = 1 ∧ x 1 = (2 : ℝ) • atom ∧
      ∀ k : ℕ, 0 < k → compositeValue loss penalty (x k) -
        compositeValue loss penalty ((2 : ℝ) • atom) ≤ 16 / ((k : ℝ) + 1) ^ 2 := by
  obtain ⟨M, x, j, hm, hx, h⟩ := exists_backtrackingFISTA (g := penalty) diff lip
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 4) 0
  have hs := h.step 0
  rw [hm, acceleratedExtrapolate_zero, hx] at hs
  obtain ⟨hj, hM, hu⟩ := hs.unique first_trial
  refine ⟨M, x, j, hm, hx, h, hj, hM, hu, fun k hk => ?_⟩
  have hb := h.fista_gap_le_uniform (convexOn_matrixCompletionSmooth _ _) diff lip
    proper convex closed optimal hk
  refine hb.trans_eq ?_
  norm_num [hm, hx, norm_smul, atom_norm]

#print axioms Space
#print axioms atom
#print axioms mask
#print axioms ray_geometry
#print axioms loss
#print axioms penalty
#print axioms indistinguishable
#print axioms first_trial
#print axioms unit_step
#print axioms optimal
#print axioms ista
#print axioms fista

end Optimlib.Examples.MatrixCompletion
