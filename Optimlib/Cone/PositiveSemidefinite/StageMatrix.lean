module

public import Optimlib.Cone.PositiveSemidefinite.DenseMargin
public import Optimlib.Cone.PositiveSemidefinite.CoefficientBudget

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.DenseSDP

open SymmetricMatrix Finset Real

variable {n m ℓ r : ℕ} [NeZero n] (P : DenseSDP n m)

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "R" => (2 : ℝ) ^ r

def retained (r : ℕ) (g t : ℝ) (x : V) : S :=
  t • P.cost + ∑ i, x i • (if g < P.matrixWeight r i then P.rows i else 0)

def stageMatrix (r : ℕ) (g t : ℝ) (x : V) : S :=
  P.retained r g t x + ((2 : ℝ) ^ r) ^ (g + 5) • (1 : S)

def slack (u : Draw .full n m ℓ) (t : ℝ) (x : V) : S :=
  t • P.cost + (rowMap (P.sample .full u)).adjoint x

variable {g : ℝ} {x : EuclideanSpace ℝ (Fin m)}

private theorem single_error (hr : 0 < r) (hw : (2 : ℝ) ^ ℓ ≤ R) (hg : 0 ≤ g)
    (u : Draw .full n m ℓ) (i : Fin m) :
    ‖(if g < P.matrixWeight r i then P.rows i else 0) - P.sample .full u i‖ ≤
      n * (2 * (R) ^ (g + 1)) := by
  have hw' : (2 : ℝ) ^ ℓ ≤ (R) ^ (g + 1) := by
    refine hw.trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two)
      (le_add_of_nonneg_left hg : 1 ≤ g + 1) (x := R)
  let Z := (if g < P.matrixWeight r i then P.rows i else (0 : S)) - P.sample .full u i
  have he (j k) : ‖Z.toMatrix j k‖ ≤ 2 * (R) ^ (g + 1) := by
    have hd : ((increment .full u i j k).val : ℝ) ≤ (R) ^ (g + 1) :=
      le_trans (by exact_mod_cast (increment .full u i j k).isLt.le) hw'
    rw [Real.norm_eq_abs]
    unfold Z
    rw [toMatrix_sub, Matrix.sub_apply, sample_apply, two_mul]
    split
    · rw [rows_apply, ← sub_sub, sub_self, zero_sub, abs_neg, Nat.abs_cast]
      exact hd.trans (le_add_of_nonneg_left (by positivity))
    next h =>
      rw [toMatrix_zero, Matrix.zero_apply, zero_sub, abs_neg]
      refine (abs_add_le _ _).trans (add_le_add (P.abs_le_of_matrixWeight_le hr hg
        (le_of_not_gt h) j k) ?_)
      rwa [Nat.abs_cast]
  change ‖Z‖ ≤ _
  rw [norm_eq_frobenius, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have ht := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun k _ =>
    pow_le_pow_left₀ (norm_nonneg _) (he j k) 2
  refine ht.trans_eq ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem retained_error (hr : 0 < r) (hw : (2 : ℝ) ^ ℓ ≤ R) (hd : 2 * (m : ℝ) * n ≤ R)
    (hg : 0 ≤ g) (hx : ‖x.ofLp‖ ≤ 1) (u : Draw .full n m ℓ) (t : ℝ) :
    ‖P.retained r g t x - P.slack u t x‖ ≤ (R) ^ (g + 2) := by
  rw [retained, slack, add_sub_add_left_eq_sub, adjoint_rowMap_apply, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin m, (n : ℝ) * (2 * (R) ^ (g + 1)) := by
      refine sum_le_sum fun i _ => ?_
      rw [← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm _ i).trans hx)).trans
        (P.single_error hr hw hg u i)
    _ = (2 * (m : ℝ) * n) * (R) ^ (g + 1) := by simp; ring
    _ ≤ (R) * (R) ^ (g + 1) := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one (by positivity)]; ring_nf

theorem stage_bounds (hr : 0 < r) (hw : (2 : ℝ) ^ ℓ ≤ R) (hd : 2 * (m : ℝ) * n ≤ R)
    (hn : 2 * (n : ℝ) ≤ R) (hg : 0 ≤ g) (hx : ‖x.ofLp‖ ≤ 1)
    (u : Draw .full n m ℓ) (t : ℝ) (hs : -1 ≤ (P.slack u t x).minEigenvalue) :
    (P.stageMatrix r g t x).toMatrix.PosDef ∧
    ‖P.stageMatrix r g t x - P.slack u t x‖ ≤ (R) ^ (g + 6) ∧
    ‖P.stageMatrix r g t x - P.stageMatrix r 0 t x‖ ≤ (R) ^ (g + 7) := by
  have hR : 2 ≤ R := le_self_pow₀ one_le_two hr.ne'
  have hR₁ := one_le_two.trans hR
  have hrpow (a : ℝ) : 2 * (R) ^ a ≤ (R) ^ (a + 1) := by
    rw [Real.rpow_add_one (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_left hR (by positivity)
  have h₁ : ‖(1 : S)‖ ≤ n := by
    have hh := (1 : S).norm_le_inner_one_of_posSemidef
      (by rw [toMatrix_one]; exact Matrix.PosSemidef.one)
    simpa only [inner_eq_trace, toMatrix_one, Matrix.one_mul, Matrix.trace_one, Fintype.card_fin] using hh
  have ha (a : ℝ) (ha : 0 ≤ a) : ‖P.stageMatrix r a t x - P.slack u t x‖ ≤ (R) ^ (a + 6) := by
    rw [stageMatrix, add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have h₅ := (P.retained_error hr hw hd ha hx u t).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith : a + 2 ≤ a + 5))
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h' := mul_le_mul_of_nonneg_left (show 1 + ‖(1 : S)‖ ≤ R from by
      have : 1 ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
      linarith) (by positivity : 0 ≤ (R) ^ (a+5))
    rw [show a + 6 = a + 5 + 1 by ring, Real.rpow_add_one (by positivity)]
    linarith only [h₅, h']
  refine ⟨?_, ha g hg, ?_⟩
  · rw [← minEigenvalue_pos_iff, stageMatrix, minEigenvalue_add_smul_one]
    let Z := P.retained r g t x - P.slack u t x
    have hz := (abs_le.mp ((abs_minEigenvalue_le_norm Z).trans
      (P.retained_error hr hw hd hg hx u t))).1
    have ht := Z.add_le_minEigenvalue_add (P.slack u t x)
    rw [show Z + P.slack u t x = P.retained r g t x from sub_add_cancel _ _] at ht
    have h₀ := one_lt_rpow (one_lt_two.trans_le hR) (by linarith : 0 < g + 2)
    have hh := (hrpow (g + 2)).trans (Real.rpow_le_rpow_of_exponent_le hR₁
      (by linarith : g + 2 + 1 ≤ g + 5))
    linarith only [hz, ht, hs, h₀, hh]
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (P.slack u t x) _).trans ?_
    have hb := (ha 0 le_rfl).trans
      (Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith : (0 : ℝ) + 6 ≤ g + 6))
    rw [norm_sub_rev (P.slack u t x)]
    exact (add_le_add (ha g hg) hb).trans (by
      rw [← two_mul, show g + 7 = g + 6 + 1 by ring]; exact hrpow _)

end Optimlib.DenseSDP
