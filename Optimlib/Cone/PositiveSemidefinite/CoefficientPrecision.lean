module

public import Optimlib.Cone.PositiveSemidefinite.DensePrecision
public import Optimlib.Cone.PositiveSemidefinite.DenseMargin
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section

namespace Optimlib.DenseSDP

variable {n m : ℕ} [NeZero n] (P : DenseSDP n m)

def dualSpectralBudget (ℓ : ℕ) : ℝ :=
  let U := (1 + (m : ℝ) * n * 2 ^ ℓ + ∑ i, ‖(P.rows i).toMatrix‖) / -P.cost.minEigenvalue
  ∑ j, Real.logb 2 (max 1 (U * |P.cost.isHermitian.eigenvalues j|))

theorem dualSpectralBudget_nonneg (ℓ : ℕ) : 0 ≤ P.dualSpectralBudget ℓ :=
  sum_nonneg fun _ _ => Real.logb_nonneg one_lt_two (le_max_left _ _)

omit [NeZero n] in
private theorem castMatrix_norm_le {N : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (hA : A.IsSymm)
    (hn : (n : ℝ) ≤ 2 ^ N) (h : matrixBits A ≤ N) :
    ‖(castMatrix A hA).toMatrix‖ ≤ ((2 : ℝ) ^ N) ^ 2 := by
  refine (Matrix.l2_opNorm_le_sqrt_card_mul_norm _).trans ?_
  rw [Fintype.card_fin, Real.sqrt_mul_self (by positivity), sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))
  refine mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (by positivity)).mpr ?_) (Nat.cast_nonneg _)
  intro i j
  have hij : rationalBits (A i j) ≤ N := by
    refine le_trans ?_ h
    exact (single_le_sum (f := fun k => rationalBits (A i k))
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (single_le_sum (f := fun k => ∑ l, rationalBits (A k l))
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  change ‖(A i j : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, Rat.cast_def, abs_div, Nat.abs_cast, ← Int.cast_abs,
    ← Int.natCast_natAbs, Int.cast_natCast]
  have hden : 1 ≤ ((A i j).den : ℝ) := by exact_mod_cast (A i j).den_pos
  refine (div_le_self (by positivity) hden).trans ?_
  unfold rationalBits at hij
  exact_mod_cast (Nat.lt_size_self (A i j).num.natAbs).le.trans
    (Nat.pow_le_pow_right (by decide) (show (A i j).num.natAbs.size ≤ N by omega))

omit [NeZero n] in
theorem cost_opNorm_le (ℓ : ℕ) : ‖P.cost.toMatrix‖ ≤ ((2 : ℝ) ^ P.inputBits .full ℓ) ^ 2 := by
  have hd := P.denseBits_le .full ℓ
  apply castMatrix_norm_le
  · exact_mod_cast ((Nat.le_mul_self n).trans (P.dimensions_le.1.trans hd)).trans
      Nat.lt_two_pow_self.le
  · exact le_trans (show matrixBits P.A₀ ≤ P.denseBits by unfold denseBits; omega) hd

theorem dualSpectralBudget_le_rank_mul (hc : ¬ P.cost.toMatrix.PosSemidef) (ℓ : ℕ) :
    P.dualSpectralBudget ℓ ≤ 17 * (P.cost.toMatrix.rank : ℝ) * P.inputBits .full ℓ := by
  let N := P.inputBits .full ℓ
  let T := (2 : ℝ) ^ N
  have hd : P.denseBits ≤ N := P.denseBits_le .full ℓ
  have hn : (n : ℝ) ≤ T := by
    unfold T
    exact_mod_cast ((Nat.le_mul_self n).trans (P.dimensions_le.1.trans hd)).trans
      Nat.lt_two_pow_self.le
  have hm : (m : ℝ) ≤ T := by
    unfold T
    exact_mod_cast (P.dimensions_le.2.trans hd).trans Nat.lt_two_pow_self.le
  have hT : 2 ≤ T := le_self_pow₀ one_le_two (P.inputBits_pos .full ℓ).ne'
  have h₁ : 1 ≤ T := one_le_two.trans hT
  have hcost : ‖P.cost.toMatrix‖ ≤ T ^ 2 := P.cost_opNorm_le ℓ
  have hsum : ∑ i, ‖(P.rows i).toMatrix‖ ≤ T ^ 3 := by
    calc
      _ ≤ ∑ _i : Fin m, T ^ 2 := by
        refine sum_le_sum fun i _ => castMatrix_norm_le _ _ hn (le_trans ?_ hd)
        exact (single_le_sum (f := fun j => matrixBits (P.A j)) (fun _ _ => Nat.zero_le _)
          (mem_univ i)).trans (Nat.le_add_left _ _)
      _ = (m : ℝ) * T ^ 2 := by simp
      _ ≤ T * T ^ 2 := by gcongr
      _ = T ^ 3 := by ring
  have hprod : (m : ℝ) * n * 2 ^ ℓ ≤ T ^ 3 := by
    by_cases hm₀ : m = 0
    · simp [hm₀]
      positivity
    have := NeZero.mk hm₀
    have hW : (2 : ℝ) ^ ℓ ≤ T := pow_le_pow_right₀ one_le_two (P.noiseBits_le .full ℓ)
    rw [pow_succ, sq]
    gcongr
  have hnum : 1 + (m : ℝ) * n * 2 ^ ℓ + ∑ i, ‖(P.rows i).toMatrix‖ ≤ T ^ 5 := by
    calc
      _ ≤ 3 * T ^ 3 := by linarith only [hprod, hsum, one_le_pow₀ (n := 3) h₁]
      _ ≤ T ^ 2 * T ^ 3 := by
        gcongr
        nlinarith only [hT]
      _ = T ^ 5 := by ring
  have hgap : 1 / T ^ 10 ≤ -P.cost.minEigenvalue := by
    refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (P.cost_gap hc)
    rw [pow_mul']
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ one_le_two hd) _
  have hU := div_le_div₀ (by positivity) hnum (by positivity) hgap
  rw [one_div, div_inv_eq_mul, ← pow_add] at hU
  rw [dualSpectralBudget, P.cost.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [← sum_filter_of_ne (p := fun j => P.cost.isHermitian.eigenvalues j ≠ 0) ?_]
  · refine (sum_le_card_nsmul _ _ (17 * (N : ℝ)) ?_).trans ?_
    · intro j _
      have hj : |P.cost.isHermitian.eigenvalues j| ≤ T ^ 2 := by
        rw [← Real.norm_eq_abs]
        exact (spectrum.norm_le_norm_of_mem
          (P.cost.isHermitian.eigenvalues_mem_spectrum_real j)).trans hcost
      have h := mul_le_mul hU hj (abs_nonneg _) (by positivity)
      rw [← pow_add] at h
      refine (Real.logb_le_logb_of_le one_lt_two (zero_lt_one.trans_le (le_max_left _ _))
        (max_le (one_le_pow₀ h₁) h)).trans ?_
      norm_num [T, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    · rw [nsmul_eq_mul, ← mul_assoc, mul_comm _ (17 : ℝ)]
  · intro j _ hj hz
    simp [hz] at hj

theorem SufficientPrecision.coefficient_budgets {δ : ℝ}
    (h : SufficientPrecision (fun x => x ^ δ)) :
    ∃ (c C₀ C₁ : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < m₀ ∧
      ∀ {n m ℓ : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m), m₀ ≤ m → m < n * (n + 1) / 2 →
        (n : ℝ) ^ C₀ ≤ (2 : ℝ) ^ ℓ →
        let N : ℝ := P.inputBits .full ℓ
        let qP := ⌈C₁ * N * (m : ℝ) ^ δ * max 1 ((m : ℝ) / n)⌉₊
        let qD := ⌈C₁ * (m : ℝ) ^ δ * (N * max 1 ((m : ℝ) / n) +
          m * P.dualSpectralBudget ℓ / n)⌉₊
        (P.b ≠ 0 → (𝔼 u : Draw .full n m ℓ, if
          |sdpPrimalMargin (rowMap (P.sample .full u)) P.rhs| ≤ ((2 : ℝ) ^ qP)⁻¹
          then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-c * m)) ∧
        (¬ P.cost.toMatrix.PosSemidef → (𝔼 u : Draw .full n m ℓ, if
          |sdpDualMargin (rowMap (P.sample .full u)) P.cost| ≤ ((2 : ℝ) ^ qD)⁻¹
          then (1 : ℝ) else 0) ≤ ((2 : ℝ) ^ ℓ) ^ (-c * m)) := by
  obtain ⟨c, C₀, C₁, m₀, hc, h₀, h₁, hm₀, h⟩ := h
  refine ⟨c, C₀, C₁, m₀, hc, h₀, h₁, hm₀, ?_⟩
  intro n m ℓ _ _ P hm hd hw N qP qD
  have hB := h P hm hd hw
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hmax : 1 ≤ max 1 ((m : ℝ) / n) := le_max_left _ _
  constructor
  · refine (hB.mono (q' := qP) ?_).1
    apply Nat.ceil_mono
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hmax
  · refine (hB.mono (q' := qD) ?_).2
    apply Nat.ceil_mono
    rw [mul_comm (P.inputBits .full ℓ : ℝ), ← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := P.dualSpectralBudget_nonneg ℓ
    exact (le_mul_of_one_le_right hN hmax).trans (le_add_of_nonneg_right (by positivity))

end Optimlib.DenseSDP
