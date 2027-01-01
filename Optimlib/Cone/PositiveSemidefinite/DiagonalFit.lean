module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Optimlib.Analysis.HeightRange
public import Optimlib.Cone.PositiveSemidefinite.Coefficients

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Optimlib.SymmetricMatrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]
  {a : κ → SymmetricMatrix ι} {Y : SymmetricMatrix ι} {b : κ → ℝ} {u B : ℝ}
  {E : Submodule ℝ (Sym2 ι → ℝ)}

theorem exists_diagonal_fit_le (hB : 16 ≤ B) (hn : (Fintype.card ι : ℝ) ≤ B)
    (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B) (ht : Y.toMatrix.trace = 1)
    (hr : ∑ i, |⟪a i, Y⟫ - u * b i| ≤ 4 * B ^ 2 * (B ^ 160)⁻¹)
    (hnear : HeightRange.Approximates ((B ^ 60)⁻¹) (coef Y) E) :
    ∃ (j : ι) (G : SymmetricMatrix ι) (w : ℝ), (coef G).ofLp ∈ E ∧ G.toMatrix j j = 1 ∧
      ∀ i, |⟪a i, G⟫ - w * b i| ≤ 2 * (Fintype.card ι : ℝ) *
        (4 * B ^ 2 * (B ^ 160)⁻¹ + Real.sqrt (Fintype.card ι) * B * (B ^ 60)⁻¹) := by
  obtain ⟨z, hz, hdist⟩ := hnear
  let M := coef.symm (WithLp.toLp 2 z)
  have hM : coef M = WithLp.toLp 2 z := coef.apply_symm_apply _
  have hMY : ‖M - Y‖ ≤ (B ^ 60)⁻¹ := by
    refine (norm_le_norm_coef _).trans ?_
    rwa [map_sub, hM, norm_sub_rev]
  have hτ : (B ^ 60)⁻¹ ≤ 1 / (2 * (Fintype.card ι : ℝ)) := by
    rw [one_div]
    refine inv_anti₀ (by positivity) ?_
    calc
      2 * (Fintype.card ι : ℝ) ≤ B * B := by gcongr; linarith only [hB]
      _ ≤ B ^ 60 := by rw [← sq]; exact pow_le_pow_right₀ (by linarith only [hB]) (by decide)
  obtain ⟨j, hj⟩ := exists_one_div_card_le_diag_of_trace_eq_one ht
  have hd := one_div_two_mul_card_le_diag_of_norm_sub_le hj (hMY.trans hτ)
  have hd₀ : 0 < M.toMatrix j j := lt_of_lt_of_le (by positivity) hd
  have hd' : (M.toMatrix j j)⁻¹ ≤ 2 * (Fintype.card ι : ℝ) := by
    rwa [inv_le_comm₀ hd₀ (by positivity), ← one_div]
  refine ⟨j, (M.toMatrix j j)⁻¹ • M, (M.toMatrix j j)⁻¹ * u, ?_, ?_, fun i => ?_⟩
  · rw [map_smul, hM, WithLp.ofLp_smul, WithLp.ofLp_toLp]
    exact E.smul_mem _ hz
  · rw [toMatrix_smul, Matrix.smul_apply, smul_eq_mul, inv_mul_cancel₀ hd₀.ne']
  · have hai := (Finset.single_le_sum (f := fun k => ‖(a k).toMatrix‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans ha
    have hF : ‖a i‖ ≤ Real.sqrt (Fintype.card ι) * B := by
      rw [norm_eq_frobenius]
      exact (Matrix.frobenius_norm_le_sqrt_card_right_mul_l2_opNorm _).trans
        (mul_le_mul_of_nonneg_left hai (Real.sqrt_nonneg _))
    have hri := (Finset.single_le_sum (f := fun k => |⟪a k, Y⟫ - u * b k|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans hr
    rw [real_inner_smul_right, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hd₀)]
    refine mul_le_mul hd' ?_ (abs_nonneg _) (by positivity)
    refine (abs_sub_le _ ⟪a i, Y⟫ _).trans ?_
    rw [← inner_sub_right, add_comm]
    exact add_le_add hri ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hF hMY (norm_nonneg _) ((norm_nonneg _).trans hF)))

theorem exists_diagonal_fit (hB : 16 ≤ B) (hn : (Fintype.card ι : ℝ) ≤ B)
    (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B) (ht : Y.toMatrix.trace = 1)
    (hr : ∑ i, |⟪a i, Y⟫ - u * b i| ≤ 4 * B ^ 2 * (B ^ 160)⁻¹)
    (hnear : HeightRange.Approximates ((B ^ 60)⁻¹) (coef Y) E) :
    ∃ (j : ι) (G : SymmetricMatrix ι) (w : ℝ), (coef G).ofLp ∈ E ∧ G.toMatrix j j = 1 ∧
      ∀ i, |⟪a i, G⟫ - w * b i| < 1 / 2 := by
  obtain ⟨j, G, w, hG, hj, hfit⟩ := exists_diagonal_fit_le hB hn ha ht hr hnear
  refine ⟨j, G, w, hG, hj, fun i => (hfit i).trans_lt ?_⟩
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hB₀ : 0 < B := by linarith only [hB]
  have hs : Real.sqrt (Fintype.card ι) ≤ B :=
    Real.sqrt_le_iff.mpr ⟨hB₀.le, hn.trans (le_self_pow₀ hB₁ (by decide))⟩
  have hε : 4 * B ^ 2 * (B ^ 160)⁻¹ ≤ (B ^ 2)⁻¹ := by
    field_simp
    exact (show 4 ≤ B by linarith only [hB]).trans (le_self_pow₀ hB₁ (by decide))
  have hτ : Real.sqrt (Fintype.card ι) * B * (B ^ 60)⁻¹ ≤ (B ^ 2)⁻¹ := by
    field_simp
    exact hs.trans (le_self_pow₀ hB₁ (by decide))
  calc
    _ ≤ 2 * B * ((B ^ 2)⁻¹ + (B ^ 2)⁻¹) := by gcongr
    _ < 1 / 2 := by field_simp; linarith only [hB]

end Optimlib.SymmetricMatrix
