module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Optimlib.Analysis.SchurBlocks

@[expose] public section

set_option autoImplicit false

open Matrix MvPolynomial

namespace Optimlib.SchurPivot

private theorem det_degree {ι σ R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A : Matrix ι ι (MvPolynomial σ R)) (ha : ∀ i j, (A i j).totalDegree ≤ 1) :
    A.det.totalDegree ≤ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine totalDegree_finsetSum_le fun e _ => ?_
  rw [Units.smul_def]
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  simpa using Finset.sum_le_card_nsmul Finset.univ _ 1 (fun i _ => ha (e i) i)

private theorem adjugate_degree {ι σ R : Type*} [DecidableEq ι] [Fintype ι] [CommRing R]
    (A : Matrix ι ι (MvPolynomial σ R)) (ha : ∀ i j, (A i j).totalDegree ≤ 1)
    (i j : ι) : (A.adjugate i j).totalDegree ≤ Fintype.card ι := by
  rw [Matrix.adjugate_apply]
  apply det_degree
  intro k l
  by_cases hk : k = j
  · rw [hk, updateRow_self, Pi.single_apply]
    split <;> simp
  · rw [updateRow_ne hk]
    exact ha k l

theorem exists_graph_polynomial {ι σ : Type*} [DecidableEq ι] [Fintype ι]
    (J : Finset ι) (P : Matrix ι ι (MvPolynomial σ ℝ))
    (hp : ∀ i j, (P i j).totalDegree ≤ 1) :
    ∃ (d : MvPolynomial σ ℝ) (G : Matrix ι ι (MvPolynomial σ ℝ)),
      d.totalDegree ≤ Fintype.card ι ∧
      (∀ i j, (G i j).totalDegree ≤ Fintype.card ι + 1) ∧
      ∀ (x : σ → ℝ) (Z K : Matrix ι ι ℝ), Z.PosDef → IsPartialInverse Z J K →
        (∀ i ∉ J, ∀ j, MvPolynomial.eval x (P i j) = Z i j) →
        MvPolynomial.eval x d = (leading Z J).det ∧ MvPolynomial.eval x d ≠ 0 ∧
          G.map (MvPolynomial.eval x) = MvPolynomial.eval x d • graph Z K := by
  let A : Matrix ↥(Jᶜ) ↥(Jᶜ) (MvPolynomial σ ℝ) := P.submatrix Subtype.val Subtype.val
  let B := Matrix.of fun i j : ι =>
    if h : i ∉ J ∧ j ∉ J then
      A.adjugate ⟨i, Finset.mem_compl.mpr h.1⟩ ⟨j, Finset.mem_compl.mpr h.2⟩
    else 0
  have ha (i j : ↥(Jᶜ)) : (A i j).totalDegree ≤ 1 := hp i j
  have hcard : Fintype.card ↥(Jᶜ) ≤ Fintype.card ι := Fintype.card_subtype_le _
  have hd := (det_degree A ha).trans hcard
  have hb (i j : ι) : (B i j).totalDegree ≤ Fintype.card ι := by
    dsimp only [B, Matrix.of_apply]
    split
    · exact (adjugate_degree A ha _ _).trans hcard
    · simp
  refine ⟨A.det, A.det • 1 - B * P, hd, ?_, ?_⟩
  · intro i j
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply]
    refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · split <;> simp [hd.trans (Nat.le_succ _)]
    · exact totalDegree_finsetSum_le fun k _ =>
        (totalDegree_mul _ _).trans (Nat.add_le_add (hb i k) (hp k j))
  · intro x Z K hz hk heval
    let f := MvPolynomial.eval x
    have he : f.mapMatrix A = leading Z J := by
      ext i j
      exact heval i (Finset.mem_compl.mp i.2) j
    have hd' : f A.det = (leading Z J).det := by rw [f.map_det, he]
    have hne := (leading_posDef hz J).det_pos.ne'
    refine ⟨hd', hd'.trans_ne hne, ?_⟩
    have hadj : f.mapMatrix A.adjugate = f A.det • leading K J := by
      rw [f.map_adjugate, he, hd', hk.leading_eq, Matrix.inv_def,
        Ring.inverse_eq_inv, smul_inv_smul₀ hne]
    have hb' : f.mapMatrix B = f A.det • K := by
      ext i j
      by_cases hi : i ∈ J
      · simp [B, hi, hk.row i hi]
      by_cases hj : j ∈ J
      · simp [B, hj, hk.symm.apply j i, hk.row j hj]
      simpa [B, hi, hj, leading] using
        Matrix.ext_iff.mpr hadj ⟨i, Finset.mem_compl.mpr hi⟩ ⟨j, Finset.mem_compl.mpr hj⟩
    have hmul : K * f.mapMatrix P = K * Z := by
      ext i j
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h : k ∈ J
      · rw [hk.symm.apply k i, hk.row k h, zero_mul, zero_mul]
      exact congrArg (K i k * ·) (heval k h j)
    change f.mapMatrix (A.det • 1 - B * P) = f A.det • graph Z K
    rw [map_sub, map_mul, hb', Matrix.smul_mul, hmul, graph, smul_sub]
    congr 1
    ext i j
    by_cases h : i = j <;> simp [h]

end Optimlib.SchurPivot
