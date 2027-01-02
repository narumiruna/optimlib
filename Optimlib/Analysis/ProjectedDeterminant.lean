module

public import Optimlib.Analysis.SharedMeasurements
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.SharedMeasurements

open Module Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {n j : ℕ}

local notation "V" => EuclideanSpace ℝ (Fin n)

def normalized (G : Grid n (n ^ 5)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => (G k i : ℝ) / (n : ℝ) ^ 4

def projected (M : Matrix (Fin n) (Fin n) ℝ) (hj : j ≤ n) (b : Fin j → V) :
    Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun i l => ∑ k, (b i) k * M k (Fin.castLE hj l)

theorem norm_normalized (hn : 2 ≤ n) (G : Grid n (n ^ 5)) : ‖normalized G‖ ≤ (n : ℝ) ^ 2 := by
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm _).trans ?_
  rw [Fintype.card_fin, Real.sqrt_mul_self hn₀.le, sq]
  refine mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (by positivity)).mpr ?_) hn₀.le
  intro i k
  change ‖(G k i : ℝ) / (n : ℝ) ^ 4‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  have hl : (G k i : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast (G k i).isLt.le
  exact hl.trans_eq (by ring)

private theorem expansion {b : Fin j → V} (hb : Orthonormal ℝ b) {x : V}
    (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∑ i, inner ℝ (b i) x • b i = x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    simp [orthonormal_iff_ite.mp hb, ite_smul]
  | zero => simp
  | add x y _ _ hx hy => simp only [inner_add_right, add_smul, sum_add_distrib, hx, hy]
  | smul a x _ hx => simp only [real_inner_smul_right, mul_smul, ← Finset.smul_sum, hx]

private theorem inverse_det_le (hn : 2 ≤ n) (hj : j ≤ n) {D M : Matrix (Fin j) (Fin j) ℝ}
    (he : D * M = 1) (hd : ∀ i k, |D i k| ≤ (n : ℝ) ^ 7) :
    ((n : ℝ) ^ (8 * j))⁻¹ ≤ |M.det| := by
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hm : |M.det| * |D.det| = 1 := by
    rw [mul_comm, ← abs_mul, ← det_mul, he, det_one, abs_one]
  refine hm.ge.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine (Matrix.det_le (abv := AbsoluteValue.abs) hd).trans ?_
  rw [Fintype.card_fin, nsmul_eq_mul, pow_mul, show (n : ℝ) ^ 8 = n * (n : ℝ) ^ 7 by ring, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj _)

theorem Valid.projected_det (hn : 2 ≤ n) {G : Grid n (n ^ 5)} {b : Fin j → V}
    (hj : j ≤ n) (hb : Orthonormal ℝ b) (h : Valid G (Submodule.span ℝ (Set.range b))) :
    ((n : ℝ) ^ (8 * j))⁻¹ ≤ |(projected (normalized G) hj b).det| := by
  suffices ∀ U : Submodule ℝ V, Valid G U → finrank ℝ U = j →
      U = Submodule.span ℝ (Set.range b) →
      ((n : ℝ) ^ (8 * j))⁻¹ ≤ |(projected (normalized G) hj b).det| by
    exact this _ h (by rw [finrank_span_eq_card hb.linearIndependent, Fintype.card_fin]) rfl
  intro U hU hdim hspan
  subst j
  obtain ⟨A, ha, hA⟩ := hU
  let x (i : Fin (finrank ℝ U)) : U := A.symm (Pi.single i 1)
  let D := Matrix.of fun i k => (n : ℝ) ^ 4 * inner ℝ (b k) (x i : V)
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  apply inverse_det_le hn hj (D := D)
  · ext i l
    have hmeas : row (G (pick U l)) (x i) = (Pi.single i 1 : Fin (finrank ℝ U) → ℝ) l :=
      congrFun ((ha (x i)).symm.trans (A.apply_symm_apply _)) l
    have hsum := congrArg (row (G (pick U l))) (expansion hb
      (show (x i : V) ∈ Submodule.span ℝ (Set.range b) from hspan ▸ (x i).property))
    rw [map_sum, hmeas] at hsum
    simp only [Pi.single_apply, eq_comm (a := l) (b := i)] at hsum
    rw [Matrix.mul_apply, Matrix.one_apply, ← hsum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul, row_apply]
    change (n : ℝ) ^ 4 * inner ℝ (b k) (x i : V) * (∑ t, (b k) t * ((G (pick U l) t : ℝ) / (n : ℝ) ^ 4)) = _
    simp_rw [← mul_div_assoc, ← Finset.sum_div, mul_comm ((b k) _)]
    field_simp
  intro i k
  have hx : ‖x i‖ ≤ 2 * (n : ℝ) ^ 2 := by
    refine ((A.symm : (Fin (finrank ℝ U) → ℝ) →L[ℝ] U).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one]
    exact hA
  unfold D
  rw [Matrix.of_apply, abs_mul, abs_of_nonneg (by positivity)]
  have h₁ := abs_real_inner_le_norm (b k) (x i : V)
  rw [hb.norm_eq_one k, one_mul] at h₁
  refine (mul_le_mul_of_nonneg_left (h₁.trans hx) (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans ?_
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn' (sq_nonneg _))
    (by positivity : 0 ≤ (n : ℝ) ^ 4)).trans_eq (by ring)

end Optimlib.SharedMeasurements
