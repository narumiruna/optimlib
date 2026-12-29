import Optimlib

set_option autoImplicit false

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Optimlib.Examples.SingularValueThresholding

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {θ r t : ℝ}
  {α β : Type*} [Fintype α] [Fintype β] {X : EuclideanSpace ℝ (ι × κ)}

theorem independent_of_columns (hθ : 0 ≤ θ) (D : ThinSVD (frobeniusEquiv ι κ X) α)
    (T : ThinSVD (frobeniusEquiv ι κ X) β) :
    D.threshold θ = T.threshold θ ∧
      Fintype.card {i // θ < D.value i} = Fintype.card {j // θ < T.value j} := by
  refine ⟨(frobeniusEquiv ι κ).symm.injective ?_, ?_⟩
  · rw [← D.singularValueThreshold_eq hθ, ← T.singularValueThreshold_eq hθ]
  · rw [← D.matrixRank_singularValueThreshold hθ, ← T.matrixRank_singularValueThreshold hθ]

theorem zero_threshold (D : ThinSVD (frobeniusEquiv ι κ X) α) :
    singularValueThreshold 0 X = X ∧ matrixRank (singularValueThreshold 0 X) = Fintype.card α :=
  ⟨singularValueThreshold_zero X, by rw [singularValueThreshold_zero]; exact D.rank_eq_card⟩

theorem rank_zero (h : matrixRank X = 0) (θ : ℝ) :
    singularValueThreshold θ X = 0 ∧ matrixRank (singularValueThreshold θ X) = 0 := by
  have hz : X = 0 := by
    let D := thinSVD (frobeniusEquiv ι κ X)
    have : IsEmpty (Fin (Module.finrank ℝ (frobeniusEquiv ι κ X).toLinearMap.range)) :=
      Fintype.card_eq_zero_iff.mp (D.rank_eq_card.symm.trans h)
    apply nuclearNorm_eq_zero.mp
    rw [D.nuclearNorm_eq_sum]
    exact Finset.sum_of_isEmpty _
  rw [hz, singularValueThreshold_zero_matrix]
  exact ⟨rfl, hz ▸ h⟩

theorem empty_matrices (X : EuclideanSpace ℝ (ι × Fin 0)) (Y : EuclideanSpace ℝ (Fin 0 × κ))
    (θ : ℝ) :
    singularValueThreshold θ X = 0 ∧ matrixRank (singularValueThreshold θ X) = 0 ∧
    singularValueThreshold θ Y = 0 ∧ matrixRank (singularValueThreshold θ Y) = 0 := by
  have hx : X = 0 := by ext i; exact i.2.elim0
  have hy : Y = 0 := by ext i; exact i.1.elim0
  simp [hx, hy, singularValueThreshold_zero_matrix, matrixRank]

theorem repeated_rectangular :
    let u := EuclideanSpace.basisFun (Fin 2) ℝ
    let v := EuclideanSpace.basisFun (Fin 3) ℝ
    let σ := fun _ : Fin 2 => (2 : ℝ)
    let A := ∑ i, σ i • rankOne ℝ (u i) (v i.succ)
    let X := (frobeniusEquiv _ _).symm A
    matrixRank X = 2 ∧
    singularValueThreshold 1 X = (frobeniusEquiv _ _).symm
      (∑ i : Fin 2, rankOne ℝ (u i) (v i.succ)) ∧
    matrixRank (singularValueThreshold 1 X) = 2 ∧ singularValueThreshold 2 X = 0 ∧
    matrixRank (singularValueThreshold 2 X) = 0 ∧
    matrixRank (singularValueThreshold 2 X) ≠ Fintype.card {i // 2 ≤ σ i} := by
  intro u v σ A X
  let D : ThinSVD (frobeniusEquiv _ _ X) (Fin 2) := ⟨u, v ∘ Fin.succ, σ,
    u.orthonormal, v.orthonormal.comp Fin.succ (Fin.succ_injective _), fun _ => by norm_num [σ],
    (frobeniusEquiv _ _).apply_symm_apply A⟩
  have h₂ := D.matrixRank_singularValueThreshold (by norm_num : (0 : ℝ) ≤ 2)
  refine ⟨D.rank_eq_card.trans (Fintype.card_fin _), ?_, ?_, ?_, ?_, ?_⟩
  · rw [D.singularValueThreshold_eq zero_le_one]
    norm_num [ThinSVD.threshold, D, σ]
  · rw [D.matrixRank_singularValueThreshold zero_le_one]
    norm_num [Fintype.card_subtype, D, σ]
  · rw [D.singularValueThreshold_eq (by norm_num : (0 : ℝ) ≤ 2)]
    simp [ThinSVD.threshold, D, σ]
  · rw [h₂]
    simp [D, σ]
  · rw [h₂]
    simp [Fintype.card_subtype, D, σ]

theorem prox_rebase {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (hr : 0 < r) (ht : 0 < t) (U : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι')
    (V : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ') (X : EuclideanSpace ℝ (ι × κ)) :
    let T := fun Y => (frobeniusEquiv ι' κ').symm (U.toContinuousLinearEquiv.toContinuousLinearMap.comp
      ((frobeniusEquiv ι κ Y).comp V.symm.toContinuousLinearEquiv.toContinuousLinearMap))
    prox (nuclearPenalty r) t (T X) = T (prox (nuclearPenalty r) t X) := by
  intro T
  rw [prox_nuclearPenalty hr ht, prox_nuclearPenalty hr ht]
  exact singularValueThreshold_rebase (mul_pos ht hr).le U V X

theorem transpose (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (ι × κ)) :
    singularValueThreshold θ (WithLp.toLp 2 fun p : κ × ι => X p.swap) =
      WithLp.toLp 2 fun p : κ × ι => singularValueThreshold θ X p.swap := by
  classical
  have h (Y : EuclideanSpace ℝ (ι × κ)) :
      (frobeniusEquiv κ ι).symm (frobeniusEquiv ι κ Y).adjoint =
        WithLp.toLp 2 fun p : κ × ι => Y p.swap := by
    ext ⟨j, i⟩
    rw [← frobeniusEquiv_basisFun, ContinuousLinearEquiv.apply_symm_apply]
    have he := (frobeniusEquiv ι κ Y).adjoint_inner_left (EuclideanSpace.basisFun κ ℝ j)
      (EuclideanSpace.basisFun ι ℝ i)
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right, frobeniusEquiv_apply, PiLp.single_apply] using he
  rw [← h, ← h, singularValueThreshold_adjoint hθ]

theorem signed_rank_one (hθ : 0 ≤ θ) {u : EuclideanSpace ℝ ι} {v : EuclideanSpace ℝ κ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a : ℝ) :
    let X := (frobeniusEquiv ι κ).symm (rankOne ℝ u v)
    singularValueThreshold θ (a • X) = softThreshold θ a • X := by
  intro X
  have pos (w : EuclideanSpace ℝ ι) (hw : ‖w‖ = 1) (b : ℝ) (hb : 0 < b) :
      let Y := (frobeniusEquiv ι κ).symm (rankOne ℝ w v)
      singularValueThreshold θ (b • Y) = max (b - θ) 0 • Y := by
    intro Y
    let D : ThinSVD (frobeniusEquiv ι κ (b • Y)) Unit := ⟨fun _ => w, fun _ => v, fun _ => b,
      orthonormal_iff_ite.mpr (by simp [hw]), orthonormal_iff_ite.mpr (by simp [hv]),
      fun _ => hb, by simp [Y]⟩
    rw [D.singularValueThreshold_eq hθ]
    simp [D, ThinSVD.threshold, Y]
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hn := pos (-u) (by rw [norm_neg, hu]) (-a) (neg_pos.mpr ha)
    have hneg : (frobeniusEquiv ι κ).symm (rankOne ℝ (-u) v) = -X := by
      simp [X]
    dsimp only at hn
    rw [hneg, neg_smul, smul_neg, neg_neg, smul_neg, ← neg_smul] at hn
    rw [hn]
    congr 1
    unfold softThreshold
    split_ifs <;> grind
  · simp [softThreshold, not_lt.mpr hθ, singularValueThreshold_zero_matrix]
  · rw [pos u hu a ha]
    congr 1
    unfold softThreshold
    split_ifs <;> grind

theorem scalar_softThreshold (hθ : 0 ≤ θ) (X : EuclideanSpace ℝ (Unit × Unit)) :
    singularValueThreshold θ X ((), ()) = softThreshold θ (X ((), ())) := by
  let u := EuclideanSpace.basisFun Unit ℝ ()
  let M := (frobeniusEquiv Unit Unit).symm (rankOne ℝ u u)
  have hm : M ((), ()) = 1 := by
    rw [← frobeniusEquiv_basisFun, show frobeniusEquiv Unit Unit M = rankOne ℝ u u from
      (frobeniusEquiv Unit Unit).apply_symm_apply _, rankOne_apply]
    change (⟪u, u⟫ • u) () = 1
    simp [u]
  have hx : X ((), ()) • M = X := by
    ext ⟨⟨⟩, ⟨⟩⟩
    simp [hm]
  have h := signed_rank_one hθ (u := u) (v := u) (by simp [u]) (by simp [u]) (X ((), ()))
  change singularValueThreshold θ (X ((), ()) • M) = softThreshold θ (X ((), ())) • M at h
  rw [hx] at h
  simp [h, hm]

end Optimlib.Examples.SingularValueThresholding

#print axioms Optimlib.ThinSVD.threshold
#print axioms Optimlib.ThinSVD.thresholdSVD
#print axioms Optimlib.ThinSVD.threshold_zero
#print axioms Optimlib.ThinSVD.opNorm_le_of_value_le
#print axioms Optimlib.ThinSVD.residualSVD
#print axioms Optimlib.ThinSVD.opNorm_sub_threshold_le
#print axioms Optimlib.singularValueThreshold
#print axioms Optimlib.singularValueThreshold_zero
#print axioms Optimlib.ThinSVD.inner_sub_threshold
#print axioms Optimlib.opNorm_sub_singularValueThreshold_le
#print axioms Optimlib.inner_sub_singularValueThreshold
#print axioms Optimlib.isProperFunction_nuclearPenalty
#print axioms Optimlib.convex_realEpigraph_nuclearPenalty
#print axioms Optimlib.lowerSemicontinuous_nuclearPenalty
#print axioms Optimlib.ThinSVD.prox_nuclearPenalty_eq
#print axioms Optimlib.prox_nuclearPenalty
#print axioms Optimlib.ThinSVD.singularValueThreshold_eq
#print axioms Optimlib.ThinSVD.matrixRank_singularValueThreshold
#print axioms Optimlib.ThinSVD.singularValueThreshold_symm_eq
#print axioms Optimlib.singularValueThreshold_zero_matrix
#print axioms Optimlib.singularValueThreshold_adjoint
#print axioms Optimlib.singularValueThreshold_rebase
#print axioms Optimlib.Examples.SingularValueThresholding.independent_of_columns
#print axioms Optimlib.Examples.SingularValueThresholding.zero_threshold
#print axioms Optimlib.Examples.SingularValueThresholding.rank_zero
#print axioms Optimlib.Examples.SingularValueThresholding.empty_matrices
#print axioms Optimlib.Examples.SingularValueThresholding.repeated_rectangular
#print axioms Optimlib.Examples.SingularValueThresholding.prox_rebase
#print axioms Optimlib.Examples.SingularValueThresholding.transpose
#print axioms Optimlib.Examples.SingularValueThresholding.signed_rank_one
#print axioms Optimlib.Examples.SingularValueThresholding.scalar_softThreshold
