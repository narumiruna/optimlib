module

public import Optimlib.Analysis.GramNuclear
public import Optimlib.Analysis.TrailingDiagonal
public import Optimlib.Analysis.SchurBounds

@[expose] public section

set_option autoImplicit false

open Matrix Finset

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Z K Y : Matrix ι ι ℝ} {J : Finset ι} {r : ℕ} {B : ℝ}

local notation "n" => Fintype.card ι
local notation "M" => Matrix ι ι ℝ

open scoped Matrix.Norms.L2Operator in
private theorem operator_nonneg (K : M) : 0 ≤ ‖K‖ := norm_nonneg K

open scoped Matrix.Norms.Frobenius

theorem Selected.factor_error (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B)
    (V : M) (ht : (Z * (V * Vᵀ)).trace ≤ 2 * (B ^ 48)⁻¹) :
    ‖V - graph Z K * V‖ ^ 2 ≤ 2 * (B ^ 43)⁻¹ ∧ ‖V - graph Z K * V‖ ≤ (B ^ 21)⁻¹ := by
  have hK := h.greedy.partialInverse hz
  have hB₀ : 0 < B := by linarith
  have h₁ : ‖V - graph Z K * V‖ ^ 2 ≤ 2 * (B ^ 43)⁻¹ := by
    refine (gram_projection_error_le hz hK.symm hK.mul_self V).trans ?_
    refine (mul_le_mul_of_nonneg_left ht (operator_nonneg K)).trans ?_
    refine (mul_le_mul_of_nonneg_right (h.inverse_bound hz hj hB hn) (by positivity)).trans ?_
    field_simp
    exact le_rfl
  refine ⟨h₁, le_of_sq_le_sq (h₁.trans ?_) (by positivity)⟩
  field_simp
  linarith

theorem Selected.gram_bounds (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B)
    (V : M) (hV : ‖V‖ = 1) (ht : (Z * (V * Vᵀ)).trace ≤ 2 * (B ^ 48)⁻¹) :
    1 / 2 ≤ ‖graph Z K * V‖ ∧
      matrixNuclearNorm (V * Vᵀ - graph Z K * (V * Vᵀ) * (graph Z K)ᵀ) ≤ 3 * (B ^ 21)⁻¹ := by
  have h₁ := (h.factor_error hz hj hB hn V ht).2
  have h₂ : (B ^ 21)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) ((show 2 ≤ B by linarith).trans
      (le_self_pow₀ (by linarith) (by decide)))
  have hdiff := (abs_norm_sub_norm_le V (graph Z K * V)).trans (h₁.trans h₂)
  rw [hV, abs_le] at hdiff
  refine ⟨by linarith only [hdiff], ?_⟩
  have he : graph Z K * (V * Vᵀ) * (graph Z K)ᵀ =
      graph Z K * V * (graph Z K * V)ᵀ := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
  rw [he]
  refine (matrixNuclearNorm_gram_sub_le _ _).trans ?_
  exact mul_le_mul (by linarith only [hdiff, hV]) h₁ (norm_nonneg _) (by norm_num)

open scoped MatrixOrder in
theorem Selected.contact (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B)
    (hY : Y.PosSemidef) (htr : Y.trace = 1) (ht : (Z * Y).trace ≤ 2 * (B ^ 48)⁻¹) :
    (∃ a ∈ J, (B ^ 10)⁻¹ ≤ 1 / (4 * J.card * B ^ 8) ∧
      1 / (4 * J.card * B ^ 8) ≤ Y a a) ∧
      matrixNuclearNorm (Y - graph Z K * Y * (graph Z K)ᵀ) ≤ 3 * (B ^ 21)⁻¹ := by
  obtain ⟨V, hV⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp hY.nonneg
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hV
  subst Y
  have hv : ‖V‖ = 1 := by
    have hsq := frobenius_norm_sq_eq_trace V
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, htr] at hsq
    change ‖V‖ ^ 2 = 1 at hsq
    nlinarith [norm_nonneg V]
  obtain ⟨hlow, hdiff⟩ := h.gram_bounds hz hj hB hn V hv ht
  have hnB : (n : ℝ) ≤ B := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) hn
  exact ⟨exists_large_trailing_diag hB hnB (h.greedy.partialInverse hz).graph_outside
    (h.graph_bound hz hB hn) hlow, hdiff⟩

end Optimlib.SchurPivot
