module

public import Optimlib.Analysis.SchurStep

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.SchurPivot

private theorem exists_residual_order {n m : ℕ} {H K : Matrix (Fin n) (Fin n) ℝ}
    {J : Finset (Fin n)} (hH : H.PosDef) (hK : IsPartialInverse H J K) (hc : J.card = m) :
    ∃ (p : Fin m → Fin n) (v : Fin m → Fin n → ℝ) (d : Fin m → ℝ),
      (∀ i, v i (p i) = 1) ∧ (∀ i j, i < j → v j (p i) = 0) ∧
      (∀ i j, |v j i| ≤ 1) ∧ (∀ i ∉ J, ∀ j, v j i = 0) ∧
      (∀ i, 0 < d i) ∧ Antitone d ∧
      (∀ b, (∀ i ∈ J, residual H K i i ≤ b) → ∀ i, d i ≤ b) ∧
      residual H K = ∑ i, d i • vecMulVec (v i) (v i) ∧
      ∀ z : ℝ, 0 < z →
        let E := residual H K - ∑ i with z ≤ d i, d i • vecMulVec (v i) (v i)
        E.PosSemidef ∧ ∀ i j, |E i j| ≤ z := by
  induction m generalizing J K with
  | zero =>
    have h0 : residual H K = 0 := by
      ext i j
      exact hK.residual_outside j (by simp [card_eq_zero.mp hc]) i
    refine ⟨Fin.elim0, Fin.elim0, Fin.elim0, ?_⟩
    simp [h0, Antitone, PosSemidef.zero]
    exact fun _ hz _ _ => hz.le
  | succ m ih =>
    obtain ⟨p, hp, hmax⟩ := J.exists_max_image (fun i => residual H K i i)
      (card_pos.mp (by rw [hc]; exact Nat.succ_pos m))
    let a := residual H K p p
    let u := fun i => residual H K p i / a
    have ha : 0 < a := hK.residual_pos hH hp
    have hstep : residual H K - a • vecMulVec u u = residual H (update H K p) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, ← mul_assoc,
        residual_update hH.isHermitian.isSymm hK.symm]
      dsimp only [u]
      rw [mul_div_cancel₀ _ ha.ne', (hK.residual_psd hH.posSemidef).isHermitian.isSymm.apply i p]
    obtain ⟨q, v, d, hdiag, htri, habs, hout, hpos, hanti, hbound, hsum, hcut⟩ :=
      ih (hK.step hH hp) (by rw [card_erase_of_mem hp, hc, Nat.succ_sub_one])
    have hd : ∀ i, d i ≤ a := hbound a fun i hi =>
      (hK.residual_diag_le hH hp i).trans (hmax i (mem_of_mem_erase hi))
    refine ⟨Fin.cons p q, Fin.cons u v, Fin.cons a d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact Fin.forall_fin_succ.mpr ⟨div_self ha.ne', hdiag⟩
    · simp [Fin.forall_fin_succ, hout p (notMem_erase p J)]
      exact htri
    · exact fun i => Fin.forall_fin_succ.mpr ⟨hK.multiplier_le hH hp hmax i, habs i⟩
    · intro i hi
      have hu : u i = 0 := by simp [u, hK.residual_outside i hi]
      exact Fin.forall_fin_succ.mpr ⟨hu, hout i (notMem_mono (erase_subset p J) hi)⟩
    · exact Fin.forall_fin_succ.mpr ⟨ha, hpos⟩
    · simp [antitone_iff_forall_lt, Fin.forall_fin_succ, hd]
      exact antitone_iff_forall_lt.mp hanti
    · intro b hb
      have hab : a ≤ b := hb p hp
      exact Fin.forall_fin_succ.mpr ⟨hab, fun i => (hd i).trans hab⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← hsum]
      exact sub_eq_iff_eq_add'.mp hstep
    · intro z hz
      simp only [sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      by_cases hza : z ≤ a
      · simp only [ite_eq_left hza, ← sub_sub, hstep, ← sum_filter]
        exact hcut z hz
      · have hsmall (i) : ¬ z ≤ d i := fun hi => hza (hi.trans (hd i))
        simp only [ite_eq_right hza, ite_eq_right (hsmall _), sum_const_zero, add_zero, sub_zero]
        exact ⟨hK.residual_psd hH.posSemidef, hK.residual_abs_le hH hz.le
          fun i hi => (hmax i hi).trans (le_of_not_ge hza)⟩

/-- Tang and Lim, arXiv:2612.27844, Appendix B.4, (97)–(98). -/
theorem exists_ordered {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    ∃ (σ : Equiv.Perm (Fin n)) (L : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ),
      (∀ i, L (σ i) i = 1) ∧ (∀ i j, i < j → L (σ i) j = 0) ∧
      (∀ i j, |L i j| ≤ 1) ∧ (∀ i, 0 < d i) ∧ Antitone d ∧
      H = L * diagonal d * Lᵀ ∧
      ∀ z : ℝ, 0 < z →
        let E := H - ∑ i : Fin n with z ≤ d i, d i • vecMulVec (L.col i) (L.col i)
        E.PosSemidef ∧ ∀ i j, |E i j| ≤ z := by
  obtain ⟨p, v, d, hdiag, htri, habs, _, hpos, hanti, _, hsum, hcut⟩ :=
    exists_residual_order (m := n) hH (initial H) (by simp)
  have hinj : Function.Injective p := by
    refine Function.Injective.of_lt_imp_ne fun i j hij he => ?_
    have h := htri i j hij
    rw [he, hdiag] at h
    exact one_ne_zero h
  have h0 : residual H 0 = H := by simp [residual, graph]
  rw [h0] at hsum hcut
  let L := Matrix.of fun i j => v j i
  refine ⟨Equiv.ofBijective p hinj.bijective_of_finite, L, d, hdiag, htri, habs, hpos,
    hanti, ?_, hcut⟩
  rw [hsum]
  ext i j
  rw [Matrix.sum_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, mul_diagonal, transpose_apply,
    mul_left_comm, ← mul_assoc]
  rfl

end Optimlib.SchurPivot
