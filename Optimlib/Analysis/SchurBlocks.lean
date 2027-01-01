module

public import Optimlib.Analysis.SchurPivot

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.SchurPivot

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def leading (Z : Matrix ι ι ℝ) (J : Finset ι) : Matrix ↥(Jᶜ) ↥(Jᶜ) ℝ :=
  Z.submatrix Subtype.val Subtype.val

def cross (Z : Matrix ι ι ℝ) (J : Finset ι) : Matrix ↥(Jᶜ) ↥J ℝ :=
  Z.submatrix Subtype.val Subtype.val

variable {Z K : Matrix ι ι ℝ} {J : Finset ι}

theorem leading_posDef (hz : Z.PosDef) (J : Finset ι) : (leading Z J).PosDef :=
  hz.submatrix Subtype.val_injective

namespace IsPartialInverse

private theorem mul_apply_compl (h : IsPartialInverse Z J K) (A : Matrix ι ι ℝ) (i j : ι) :
    (K * A) i j = ∑ k : ↥(Jᶜ), K i k * A k j := by
  rw [Matrix.mul_apply, ← sum_add_sum_compl J, ← sum_coe_sort Jᶜ, add_eq_right]
  exact sum_eq_zero fun k hk => by rw [h.symm.apply k i, h.row k hk, zero_mul]

theorem leading_eq (h : IsPartialInverse Z J K) :
    leading K J = (leading Z J)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  ext i j
  change (∑ k : ↥(Jᶜ), K i k * Z k j) = _
  rw [← h.mul_apply_compl Z, h.solve j (mem_compl.mp j.2)]
  simp [Matrix.one_apply]

theorem cross_eq (h : IsPartialInverse Z J K) :
    cross (graph Z K) J = -((leading Z J)⁻¹ * cross Z J) := by
  rw [← h.leading_eq]
  ext i j
  change graph Z K i j = -(∑ k : ↥(Jᶜ), K i k * Z k j)
  have hij := (ne_of_mem_of_not_mem j.2 (mem_compl.mp i.2)).symm
  rw [← h.mul_apply_compl Z, graph, Matrix.sub_apply, Matrix.one_apply_ne hij, zero_sub]

theorem schur_eq (h : IsPartialInverse Z J K) (hz : Z.IsSymm) :
    (residual Z K).submatrix (Subtype.val : J → ι) Subtype.val =
      Z.submatrix (Subtype.val : J → ι) Subtype.val - (cross Z J)ᵀ * (leading Z J)⁻¹ * cross Z J := by
  rw [Matrix.mul_assoc, sub_eq_add_neg, ← Matrix.mul_neg, ← h.cross_eq, cross,
    transpose_submatrix, hz.eq]
  ext i j
  change (Z * graph Z K) i j = Z i j + ∑ k : ↥(Jᶜ), Z i k * graph Z K k j
  rw [Matrix.mul_apply, ← sum_add_sum_compl J, ← sum_coe_sort Jᶜ,
    sum_eq_single_of_mem (j : ι) j.2]
  · rw [h.graph_row j.2, Matrix.one_apply_eq, mul_one]
  · intro k hk hne
    rw [h.graph_row hk, Matrix.one_apply_ne hne, mul_zero]

theorem unique {K' : Matrix ι ι ℝ} (h : IsPartialInverse Z J K)
    (h' : IsPartialInverse Z J K') : K = K' := by
  ext i j
  by_cases hi : i ∈ J
  · rw [h.row i hi, h'.row i hi]
  by_cases hj : j ∈ J
  · rw [h.symm.apply j i, h'.symm.apply j i, h.row j hj, h'.row j hj]
  exact Matrix.ext_iff.mpr (h.leading_eq.trans h'.leading_eq.symm)
    ⟨i, mem_compl.mpr hi⟩ ⟨j, mem_compl.mpr hj⟩

theorem unique_and_graph_eq_of_eq_outside {Z' K' : Matrix ι ι ℝ} (h : IsPartialInverse Z J K)
    (h' : IsPartialInverse Z' J K') (heq : ∀ i ∉ J, ∀ j, Z i j = Z' i j) :
    K = K' ∧ graph Z K = graph Z' K' := by
  have hmul : K * Z = K * Z' := by
    ext i j
    rw [h.mul_apply_compl Z, h.mul_apply_compl Z']
    exact sum_congr rfl fun k _ => by rw [heq k (mem_compl.mp k.2)]
  have h₀ : IsPartialInverse Z' J K := by
    refine ⟨h.symm, h.row, ?_⟩
    rw [← hmul]
    exact h.solve
  have hk := h₀.unique h'
  exact ⟨hk, by rw [graph, graph, hmul, hk]⟩

end IsPartialInverse

end Optimlib.SchurPivot
