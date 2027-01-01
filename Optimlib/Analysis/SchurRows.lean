module

public import Optimlib.Analysis.SchurContact

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {Z K Y : Matrix ι ι ℝ} {J : Finset ι} {r m : ℕ} {B u : ℝ}
  {A : Fin m → Matrix ι ι ℝ} {b : Fin m → ℝ}

private theorem row_error_le {a : ι} {T : Matrix ι ι ℝ}
    (hB : 0 < B) (hy : 0 < Y a a)
    (hdiff : matrixNuclearNorm (Y - T * Y * Tᵀ) ≤ 3 * (B ^ 21)⁻¹)
    (ha : ∑ i, ‖A i‖ ≤ B)
    (hr : ∑ i, |(A i * Y).trace - u * b i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹) (i : Fin m) :
    let H := (Y a a)⁻¹ • Y
    let G := T * H * Tᵀ
    |(A i * G).trace - (u / Y a a) * b i| ≤
      (4 * B ^ 2 * (B ^ 56)⁻¹ + 3 * (B ^ 20)⁻¹) / Y a a := by
  have hai := (single_le_sum (f := fun k => ‖A k‖)
    (fun _ _ => norm_nonneg _) (mem_univ i)).trans ha
  have hri := (single_le_sum (f := fun k => |(A k * Y).trace - u * b k|)
    (fun _ _ => abs_nonneg _) (mem_univ i)).trans hr
  dsimp only
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    inv_mul_eq_div, div_mul_eq_mul_div, ← sub_div, abs_div, abs_of_pos hy]
  refine div_le_div_of_nonneg_right ?_ hy.le
  refine (abs_sub_le _ (A i * Y).trace _).trans ?_
  rw [abs_sub_comm, ← Matrix.trace_sub, ← Matrix.mul_sub, add_comm]
  refine add_le_add hri ((abs_trace_mul_le_opNorm_mul_nuclearNorm _ _).trans ?_)
  exact (mul_le_mul hai hdiff (matrixNuclearNorm_nonneg _) hB.le).trans_eq (by field_simp)

private theorem row_error_lt {y : ℝ} (hB : 16 ≤ B) (hm : (m : ℝ) ≤ B)
    (hm₀ : 0 < m) (hy : (B ^ 10)⁻¹ ≤ y) :
    (4 * B ^ 2 * (B ^ 56)⁻¹ + 3 * (B ^ 20)⁻¹) / y < 1 / (8 * m) := by
  have hB₀ : 0 < B := by linarith
  have hε : 4 * B ^ 2 * (B ^ 56)⁻¹ ≤ (B ^ 20)⁻¹ := by
    field_simp
    exact (show 4 ≤ B by linarith).trans (le_self_pow₀ (by linarith) (by decide))
  calc
    _ ≤ ((B ^ 20)⁻¹ + 3 * (B ^ 20)⁻¹) / (B ^ 10)⁻¹ := by gcongr
    _ < 1 / (8 * B) := by
      field_simp
      linarith only [pow_le_pow_left₀ (by norm_num) hB 9]
    _ ≤ 1 / (8 * m) := by gcongr

theorem Selected.exists_rows (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) (hB : 16 ≤ B) (hn : (2 : ℝ) ^ Fintype.card ι ≤ B)
    (hm : (m : ℝ) ≤ B) (hY : Y.PosSemidef) (htr : Y.trace = 1)
    (ht : (Z * Y).trace ≤ 2 * (B ^ 48)⁻¹) (ha : ∑ i, ‖A i‖ ≤ B)
    (hr : ∑ i, |(A i * Y).trace - u * b i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹) :
    ∃ a ∈ J, (B ^ 10)⁻¹ ≤ Y a a ∧
      let H := (Y a a)⁻¹ • Y
      let G := graph Z K * H * (graph Z K)ᵀ
      H a a = 1 ∧ G a a = 1 ∧ ∀ i, |(A i * G).trace - (u / Y a a) * b i| < 1 / (8 * m) := by
  obtain ⟨⟨a, haJ, hlo, hdiag⟩, hdiff⟩ := h.contact hz hj hB hn hY htr ht
  have hy := hlo.trans hdiag
  have hB₀ : 0 < B := by linarith only [hB]
  have hy₀ : 0 < Y a a := lt_of_lt_of_le (by positivity) hy
  have hH : ((Y a a)⁻¹ • Y) a a = 1 := by
    rw [Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy₀.ne']
  refine ⟨a, haJ, hy, hH, ?_, fun i => ?_⟩
  · simpa [Matrix.mul_apply, (h.greedy.partialInverse hz).graph_row haJ, Matrix.one_apply] using hH
  · exact (row_error_le hB₀ hy₀ hdiff ha hr i).trans_lt (row_error_lt hB hm i.pos hy)

end Optimlib.SchurPivot
