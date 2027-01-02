module

public import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.LeadingFactor

open Matrix Finset

variable {R : Type*} [CommRing R] {n j : ℕ}
variable {L : Matrix (Fin n) (Fin n) R} {t : Fin n → R}

def leading (S : Matrix (Fin n) (Fin n) R) (hj : j ≤ n) : R :=
  (S.submatrix (Fin.castLE hj) (Fin.castLE hj)).det

def insertLast (k i : Fin n) : Fin (k.val+1) → Fin n :=
  Fin.lastCases (motive := fun _ => Fin n) i (Fin.castLE k.isLt.le)

def columnMinor (S : Matrix (Fin n) (Fin n) R) (k i : Fin n) : R :=
  (S.submatrix (insertLast k i) (Fin.castLE k.isLt)).det

private theorem triangular (hL : L.IsLowerTriangular) (hj : j ≤ n) :
    (L.submatrix (Fin.castLE hj) (Fin.castLE hj)).IsLowerTriangular :=
  fun _ _ h => hL (Fin.strictMono_castLE hj h)

private theorem first_columns (hL : L.IsLowerTriangular) (ho : ∀ i, L i i = 1)
    (hj : j ≤ n) (r : Fin j → Fin n) :
    ((L * diagonal t * Lᵀ).submatrix r (Fin.castLE hj)).det =
      (L.submatrix r (Fin.castLE hj)).det * ∏ i, t (Fin.castLE hj i) := by
  let a := Fin.castLE hj
  have he : (L * diagonal t * Lᵀ).submatrix r a =
      L.submatrix r a * diagonal (t ∘ a) * (L.submatrix a a)ᵀ := by
    ext i k
    rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply]
    symm
    refine Fintype.sum_of_injective a (Fin.castLE_injective hj) _ _ ?_ ?_
    · intro l hl
      have hkl : a k < l := by
        by_contra! h
        have hl' : l.val < j := lt_of_le_of_lt h k.isLt
        exact hl ⟨⟨l.val, hl'⟩, rfl⟩
      exact mul_eq_zero_of_right _ (hL hkl)
    intro l
    rw [Matrix.mul_diagonal, Matrix.mul_diagonal]
    rfl
  have hd : (L.submatrix a a).det = 1 := by
    rw [det_of_isLowerTriangular _ (triangular hL hj)]
    simp [ho]
  rw [he, det_mul, det_transpose, hd, mul_one, det_mul, det_diagonal]
  rfl

theorem leading_eq (hL : L.IsLowerTriangular) (ho : ∀ i, L i i = 1) (hj : j ≤ n) :
    leading (L * diagonal t * Lᵀ) hj = ∏ i, t (Fin.castLE hj i) := by
  rw [leading, first_columns hL ho, det_of_isLowerTriangular _ (triangular hL hj)]
  simp [ho]

theorem leading_succ (hL : L.IsLowerTriangular) (ho : ∀ i, L i i = 1) (k : Fin n) :
    leading (L * diagonal t * Lᵀ) k.isLt = leading (L * diagonal t * Lᵀ) k.isLt.le * t k := by
  rw [leading_eq hL ho, leading_eq hL ho, Fin.prod_univ_castSucc]
  rfl

theorem columnMinor_eq (hL : L.IsLowerTriangular) (ho : ∀ i, L i i = 1) (k i : Fin n) :
    columnMinor (L * diagonal t * Lᵀ) k i = L i k * leading (L * diagonal t * Lᵀ) k.isLt := by
  have hu : (L.submatrix (insertLast k i) (Fin.castLE k.isLt)).IsLowerTriangular := by
    intro l r hl
    change l < r at hl
    rw [submatrix_apply]
    apply hL
    induction l using Fin.lastCases with
    | last => exact False.elim ((not_lt_of_ge (Fin.le_last _)) hl)
    | cast l =>
      simp only [insertLast, Fin.lastCases_castSucc]
      exact Fin.strictMono_castLE k.isLt hl
  rw [columnMinor, first_columns hL ho, leading_eq hL ho, det_of_isLowerTriangular _ hu,
    Fin.prod_univ_castSucc]
  simp only [submatrix_apply, insertLast, Fin.lastCases_castSucc, Fin.lastCases_last]
  have he (l : Fin k.val) : L (Fin.castLE k.isLt.le l) (Fin.castLE k.isLt l.castSucc) = 1 :=
    ho _
  simp_rw [he, prod_const_one, one_mul]
  rfl

end Optimlib.LeadingFactor
