module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Optimlib.Analysis.PivotPredictions
public import Optimlib.Analysis.SliceCoordinates

@[expose] public section

set_option autoImplicit false

open Module Matrix MvPolynomial

namespace Optimlib.PivotRecords

theorem exists_chart {n m s : ℕ} (t : Active n m)
    (E : Submodule ℝ (Fin m → ℝ)) (he : finrank ℝ E = s) (hs : 1 ≤ s)
    {v : ℝ} (hv : v ≠ 0) :
    let d := params m s (trailing t).card
    ∃ (P : Fin m → MvPolynomial (Fin d) ℝ) (w : MvPolynomial (Fin d) ℝ)
      (D : Matrix (Fin n) (Fin n) (MvPolynomial (Fin d) ℝ)),
      (∀ i, (P i).totalDegree ≤ 1) ∧ w.totalDegree ≤ 1 ∧
      (∀ i j, (D i j).totalDegree ≤ 1) ∧
      ∀ x ∈ E, x t.val.1 = v → ∀ (u : ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
        H.IsSymm → (∀ a, t.val.2.2.1 = some a → H a a = 1) →
        ∃ z : Fin d → ℝ, (∀ i, MvPolynomial.eval z (P i) = x i) ∧ MvPolynomial.eval z w = u ∧
          ∀ a, t.val.2.2.1 = some a → ∀ i ∈ trailing t, ∀ j ∈ trailing t,
            MvPolynomial.eval z (D i j) = H i j := by
  obtain ⟨P, w, hP, hw, hfit⟩ := PolynomialCount.exists_slice_with_scalar E he hs t.val.1 hv
  rcases t.property with ⟨hj, ht⟩ | ⟨hj, a, ha, ht⟩
  · change (trailing t).card = rank m at hj
    rw [params, ite_eq_left hj]
    refine ⟨P, w, 0, hP, hw, fun i j => by simp, ?_⟩
    intro x hx hstar u H _ _
    obtain ⟨z, hz, hu⟩ := hfit x hx hstar u
    exact ⟨z, hz, hu, fun b hb => by simp [ht] at hb⟩
  · change (trailing t).card < rank m at hj
    let K := (trailing t).sym2.erase s(a, a)
    have haa : s(a, a) ∈ (trailing t).sym2 := Finset.mk_mem_sym2_iff.mpr ⟨ha, ha⟩
    have hsize : (trailing t).sym2.card = size (trailing t).card := by
      rw [Finset.card_sym2, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm, size]
    have hcard : Fintype.card (Fin s ⊕ ↥K) = params m s (trailing t).card := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem haa,
        params, ite_eq_right hj.ne, ← hsize, Nat.add_sub_assoc (Finset.card_pos.mpr ⟨_, haa⟩)]
    let e := Fintype.equivFinOfCardEq hcard
    let f := fun i : Fin s => e (.inl i)
    let Q (p : Sym2 (Fin n)) : MvPolynomial (Fin (params m s (trailing t).card)) ℝ :=
      if h : p ∈ K then X (e (.inr ⟨p, h⟩)) else 1
    refine ⟨fun i => rename f (P i), rename f w, Matrix.of fun i j => Q s(i, j),
      fun i => (totalDegree_rename_le _ _).trans (hP i),
      (totalDegree_rename_le _ _).trans hw, ?_, ?_⟩
    · intro i j
      rw [Matrix.of_apply]
      unfold Q
      split <;> simp
    · intro x hx hstar u H hH hdiag
      obtain ⟨y, hy, hu⟩ := hfit x hx hstar u
      let U := Sym2.lift ⟨H, fun i j => hH.apply j i⟩
      let z := Sum.elim y (fun p : ↥K => U p.val) ∘ e.symm
      have hz : z ∘ f = y := by
        funext i
        simp [z, f]
      refine ⟨z, fun i => ?_, ?_, ?_⟩
      · rw [eval_rename, hz, hy]
      · rw [eval_rename, hz, hu]
      · intro _ _ i hi j hj
        change MvPolynomial.eval z (Q s(i, j)) = U s(i, j)
        by_cases hij : s(i, j) = s(a, a)
        · rw [hij]
          simp [Q, K, U, hdiag a ht]
        · have h : s(i, j) ∈ K :=
            Finset.mem_erase.mpr ⟨hij, Finset.mk_mem_sym2_iff.mpr ⟨hi, hj⟩⟩
          simp [Q, h, z]

end Optimlib.PivotRecords
