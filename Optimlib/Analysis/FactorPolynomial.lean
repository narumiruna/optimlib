module

public import Optimlib.Analysis.RationalLDL
public import Optimlib.Analysis.PolynomialWeight
import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.LeadingFactor

open MvPolynomial Matrix Finset PolynomialCount
open scoped Classical

variable {σ : Type} {n : ℕ}

local notation "Poly" => MvPolynomial σ ℝ
local notation "Sq" => Matrix (Fin n) (Fin n) ℝ


private def Allowed (U : Finset σ) (d : ℕ) (p : MvPolynomial σ ℝ) : Prop :=
  p.totalDegree ≤ d ∧ p.vars ⊆ U

private theorem weighted_one {U : Finset σ} {d : ℕ} {p : Poly}
    (hp : Allowed U d p) (a : ℝ) : Allowed U d (C a * p) := by
  refine ⟨?_, (vars_mul _ _).trans (union_subset (by simp) hp.2)⟩
  simpa only [weightedTotalDegree_one, totalDegree_C, zero_add] using
    (wt_mul (1 : σ → ℕ) (C a) p).trans (add_le_add le_rfl
      ((weightedTotalDegree_one p).trans_le hp.1))

private theorem fixed_sum {U : Finset σ} {d : ℕ} {p : Fin n → Poly}
    (hp : ∀ i, Allowed U d (p i)) (a : Fin n → ℝ) : Allowed U d (∑ i, C (a i) * p i) := by
  refine ⟨totalDegree_finsetSum_le (fun i _ => (weighted_one (hp i) (a i)).1), ?_⟩
  exact (vars_sum_subset _ _).trans (biUnion_subset.mpr fun i _ => (weighted_one (hp i) _).2)

private theorem allowed_minor {U : Finset σ} {A : Matrix (Fin n) (Fin n) Poly}
    (hA : ∀ i k, Allowed U 1 (A i k)) {j : ℕ} (r c : Fin j → Fin n) :
    Allowed U j (A.submatrix r c).det := by
  constructor
  · rw [← weightedTotalDegree_one]
    refine (wt_det _ _ (D := 1) fun i k => (weightedTotalDegree_one _).trans_le
      (hA (r i) (c k)).1).trans ?_
    simp
  rw [Matrix.det_apply']
  refine (vars_sum_subset _ _).trans (biUnion_subset.mpr fun e _ =>
    (vars_mul _ _).trans (union_subset ?_ ?_))
  · rw [← map_intCast (MvPolynomial.C : ℝ →+* Poly)]
    rw [vars_C]
    exact empty_subset _
  exact (vars_prod _).trans (biUnion_subset.mpr fun i _ => (hA (r (e i)) (c i)).2)

theorem column_polynomials (G : Sq) (U : Finset σ) (A : Matrix (Fin n) (Fin n) Poly)
    (hA : ∀ i k, (A i k).totalDegree ≤ 1) (hu : ∀ i k, (A i k).vars ⊆ U) (k : Fin n) :
    ∃ (q : Poly) (p : Fin n → Poly),
      q.totalDegree ≤ k.val + 1 ∧ q.vars ⊆ U ∧
      (∀ i, (p i).totalDegree ≤ k.val + 1 ∧ (p i).vars ⊆ U) ∧
      ∀ x : σ → ℝ, let B := A.map (eval x)
        (eval x q = leading (Gᵀ * B * G) k.isLt) ∧
        (IsUnit G → B.PosDef → 0 < eval x q) ∧
        ∀ i, factor G B i k = eval x (p i) / eval x q := by
  let T := Gᵀ.map (MvPolynomial.C : ℝ →+* Poly) * A
  let S := T * G.map (MvPolynomial.C : ℝ →+* Poly)
  have ht (i l) : Allowed U 1 (T i l) :=
    fixed_sum (p := fun j => A j l) (fun j => ⟨hA j l, hu j l⟩) (Gᵀ i)
  have hs (i l) : Allowed U 1 (S i l) := by
    simp only [S, Matrix.mul_apply, Matrix.map_apply, mul_comm _ (C _)]
    exact fixed_sum (p := T i) (ht i) (fun j => G j l)
  have hq := allowed_minor hs (Fin.castLE k.isLt) (Fin.castLE k.isLt)
  refine ⟨leading S k.isLt, (fun i => ∑ j, C (Gᵀ⁻¹ i j) * columnMinor S k j), hq.1, hq.2,
    fun i => fixed_sum (p := columnMinor S k)
      (fun j => allowed_minor hs (insertLast k j) (Fin.castLE k.isLt)) (Gᵀ⁻¹ i), ?_⟩
  intro x B
  have he (M : Sq) : (M.map (MvPolynomial.C : ℝ →+* Poly)).map (eval x) = M := by
    ext
    exact eval_C _
  have he' : S.map (eval x) = Gᵀ * B * G := by
    rw [show S = T * G.map _ from rfl, Matrix.map_mul, he]
    unfold T
    rw [Matrix.map_mul, he]
  have hm {j : ℕ} (r c : Fin j → Fin n) :
      eval x (S.submatrix r c).det = ((Gᵀ * B * G).submatrix r c).det := by
    rw [← he', submatrix_map, RingHom.map_det]
    rfl
  have hl : eval x (leading S k.isLt) = leading (Gᵀ * B * G) k.isLt := hm _ _
  refine ⟨hl, fun hG hB => hl.symm ▸ leading_pos (posDef_change hB hG) k.isLt, ?_⟩
  intro i
  rw [factor, Matrix.mul_apply, map_sum, Finset.sum_div, hl]
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, eval_C, columnMinor, hm, lower, Matrix.of_apply, mul_div_assoc]
  rfl

end Optimlib.LeadingFactor
