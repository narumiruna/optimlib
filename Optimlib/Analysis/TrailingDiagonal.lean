module

public import Optimlib.Analysis.GramEnergy

@[expose] public section

set_option autoImplicit false

open scoped Matrix

namespace Optimlib

open scoped Matrix.Norms.Frobenius in
private theorem le_sum_trailing_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ι} {T V : Matrix ι ι ℝ} {B : ℝ}
    (hB : 0 < B) (hzero : ∀ j ∉ J, ∀ i, T i j = 0)
    (hop : (open scoped Matrix.Norms.L2Operator in ‖T‖) ≤ B ^ 4)
    (hV : 1 / 2 ≤ ‖T * V‖) :
    1 / (4 * B ^ 8) ≤ ∑ i ∈ J, (V * Vᵀ) i i := by
  let W : Matrix ι ι ℝ := Matrix.of fun i j => if i ∈ J then V i j else 0
  have hprod : T * V = T * W := by
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ J
    · simp [W, hk]
    · simp [hzero k hk]
  have hW : ‖W‖ ^ 2 = ∑ i ∈ J, (V * Vᵀ) i i := by
    calc
      _ = (W * Wᴴ).trace := Matrix.frobenius_norm_sq_eq_trace W
      _ = ∑ i, if i ∈ J then (V * Vᵀ) i i else 0 := by
        rw [Matrix.trace]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : i ∈ J <;> simp [W, Matrix.mul_apply, hi]
      _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [hprod] at hV
  have h : 1 / 2 ≤ B ^ 4 * ‖W‖ :=
    hV.trans ((opNorm_mul_frobenius_le T W).trans
      (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
  have hs := pow_le_pow_left₀ (by norm_num) h 2
  rw [mul_pow, ← pow_mul, hW] at hs
  rw [div_le_iff₀' (by positivity)]
  linarith only [hs]

theorem exists_large_trailing_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Finset ι} {T V : Matrix ι ι ℝ} {B : ℝ}
    (hB : 16 ≤ B) (hnB : (Fintype.card ι : ℝ) ≤ B)
    (hzero : ∀ j ∉ J, ∀ i, T i j = 0)
    (hop : (open scoped Matrix.Norms.L2Operator in ‖T‖) ≤ B ^ 4)
    (hV : 1 / 2 ≤ (open scoped Matrix.Norms.Frobenius in ‖T * V‖)) :
    ∃ a ∈ J, (B ^ 10)⁻¹ ≤ 1 / (4 * J.card * B ^ 8) ∧
      1 / (4 * J.card * B ^ 8) ≤ (V * Vᵀ) a a := by
  have hB₀ : 0 < B := by linarith
  have hsum := le_sum_trailing_diag hB₀ hzero hop hV
  have hJ := Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) hsum).ne'
  have hJ₀ : (0 : ℝ) < J.card := by exact_mod_cast hJ.card_pos
  have havg : ∑ _i ∈ J, 1 / (4 * J.card * B ^ 8) ≤ ∑ i ∈ J, (V * Vᵀ) i i := by
    rw [Finset.sum_const, nsmul_eq_mul]
    convert hsum using 1
    field_simp
  obtain ⟨a, ha, hdiag⟩ := Finset.exists_le_of_sum_le hJ havg
  refine ⟨a, ha, ?_, hdiag⟩
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have hJB : (J.card : ℝ) ≤ B := (Nat.cast_le.mpr J.card_le_univ).trans hnB
  calc
    4 * (J.card : ℝ) * B ^ 8 ≤ B * B * B ^ 8 := by gcongr; linarith
    _ = B ^ 10 := by ring

end Optimlib
