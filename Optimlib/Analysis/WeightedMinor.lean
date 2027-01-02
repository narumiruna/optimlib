module

public import Optimlib.Analysis.MinorExpansion
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix Finset Set.powersetCard

variable {n j : ℕ}

theorem det_weighted_minors (A B : Matrix (Fin n) (Fin j) ℝ) (t : Fin n → ℝ) :
    (Aᵀ * diagonal t * B).det =
      ∑ s : Set.powersetCard (Fin n) j,
        (∏ i, t (ofFinEmbEquiv.symm s i)) *
        ((A.submatrix (ofFinEmbEquiv.symm s) id).det * (B.submatrix (ofFinEmbEquiv.symm s) id).det) := by
  rw [det_mul_sum_minors]
  refine sum_congr rfl fun s _ => ?_
  let f := ofFinEmbEquiv.symm s
  have he : (Aᵀ * diagonal t).submatrix id f =
      Matrix.of fun i k => t (f k) * (A.submatrix f id)ᵀ i k := by
    ext i k
    simp [mul_comm]
  rw [he, det_mul_row, det_transpose, mul_assoc]

theorem leading_minor_le (A : Matrix (Fin n) (Fin j) ℝ) {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hj : j ≤ n) :
    (∏ i, t (Fin.castLE hj i)) * (A.submatrix (Fin.castLE hj) id).det ^ 2 ≤
      (Aᵀ * diagonal t * A).det := by
  rw [det_weighted_minors, sq]
  refine le_trans ?_ (single_le_sum (fun s _ => mul_nonneg (prod_nonneg fun _ _ => ht _)
    (mul_self_nonneg _)) (mem_univ (ofFinEmbEquiv (Fin.castLEOrderEmb hj))))
  rw [Equiv.symm_apply_apply]
  exact le_rfl

private theorem det_gram_le {A : Matrix (Fin n) (Fin j) ℝ}
    (hj : j ≤ n) (h : ∀ i k, |A i k| ≤ (n : ℝ) ^ 2) :
    (∑ s : Set.powersetCard (Fin n) j, (A.submatrix (ofFinEmbEquiv.symm s) id).det ^ 2) ≤
      (n : ℝ) ^ (6 * j) := by
  have he := det_weighted_minors A A (fun _ => 1)
  simp only [prod_const_one, one_mul, diagonal_one, Matrix.mul_one, ← sq] at he
  rw [← he]
  have ha (i k) : |(Aᵀ * A) i k| ≤ (n : ℝ) ^ 5 := by
    rw [Matrix.mul_apply]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, ((n : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
        refine sum_le_sum fun l _ => ?_
        rw [abs_mul]
        exact mul_le_mul (h l i) (h l k) (abs_nonneg _) (sq_nonneg _)
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine (le_abs_self _).trans ((Matrix.det_le (abv := AbsoluteValue.abs) ha).trans ?_)
  rw [nsmul_eq_mul, Fintype.card_fin, pow_mul, show (n : ℝ) ^ 6 = n * (n : ℝ) ^ 5 by ring, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast (Nat.factorial_le_pow j).trans (Nat.pow_le_pow_left hj _)

private theorem index_le (hj : j ≤ n) (f : Fin j ↪o Fin n) (i : Fin j) :
    Fin.castLE hj i ≤ f i := by
  change i.val ≤ (f i).val
  cases j with
  | zero => exact Fin.elim0 i
  | succ j =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (f.strictMono i.castSucc_lt_succ))

theorem abs_det_weighted_le {A B : Matrix (Fin n) (Fin j) ℝ} {t : Fin n → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hmono : Antitone t) (hj : j ≤ n)
    (hA : ∀ i k, |A i k| ≤ (n : ℝ) ^ 2) (hB : ∀ i k, |B i k| ≤ (n : ℝ) ^ 2) :
    |(Aᵀ * diagonal t * B).det| ≤ (n : ℝ) ^ (6 * j) * ∏ i, t (Fin.castLE hj i) := by
  rw [det_weighted_minors, mul_comm]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let D (M : Matrix (Fin n) (Fin j) ℝ) (s : Set.powersetCard (Fin n) j) :=
    (M.submatrix (ofFinEmbEquiv.symm s) id).det
  calc
    _ ≤ ∑ s, (∏ i, t (Fin.castLE hj i)) * ((D A s ^ 2 + D B s ^ 2) / 2) := by
      refine sum_le_sum fun s _ => ?_
      rw [abs_mul, abs_of_nonneg (prod_nonneg fun _ _ => ht _)]
      refine mul_le_mul (prod_le_prod₀ (fun _ _ => ht _) (fun i _ => hmono
        (index_le hj (ofFinEmbEquiv.symm s) i))) ?_ (abs_nonneg _) (prod_nonneg fun _ _ => ht _)
      change |D A s * D B s| ≤ _
      exact abs_le.mpr ⟨by linarith only [sq_nonneg (D A s + D B s)],
        by linarith only [sq_nonneg (D A s - D B s)]⟩
    _ ≤ _ := by
      rw [← Finset.mul_sum, ← Finset.sum_div, sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => ht _)
      unfold D
      linarith only [det_gram_le hj hA, det_gram_le hj hB]

end Optimlib
