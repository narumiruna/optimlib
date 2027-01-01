module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Optimlib.Analysis.SchurBlocks
public import Optimlib.Analysis.SchurSelection

@[expose] public section

set_option autoImplicit false

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Z K : Matrix ι ι ℝ}
  {J : Finset ι} {r : ℕ} {B τ : ℝ}

local notation "n" => Fintype.card ι

omit [DecidableEq ι] in
private theorem submatrix_norm_le {κ μ : Type*} [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ]
    {A : Matrix ι ι ℝ} {d : ℝ} (h : ∀ i j, |A i j| ≤ d) (hd : 0 ≤ d)
    {a : κ → ι} {b : μ → ι} (ha : Function.Injective a) (hb : Function.Injective b) :
    ‖A.submatrix a b‖ ≤ n * d := by
  refine (l2_opNorm_le_sqrt_card_mul_norm _).trans ?_
  refine mul_le_mul ?_ ?_ (open scoped Matrix.Norms.Elementwise in
    norm_nonneg (A.submatrix a b)) (by positivity)
  · apply (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (Fintype.card_le_of_injective _ ha))
      (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hb)) (by positivity) (by positivity)
  · open scoped Matrix.Norms.Elementwise in
    exact (Matrix.norm_le_iff hd).mpr fun i j => h (a i) (b j)

private theorem Greedy.graph_bound (h : Greedy Z τ J K) (hz : Z.PosDef) (i j : ι) :
    |graph Z K i j| ≤ (2 : ℝ) ^ n :=
  (h.graph_le hz i j).trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))

private theorem Greedy.inverse_bound (h : Greedy Z τ J K) (hz : Z.PosDef)
    (ht : 0 < τ) (i j : ι) : |K i j| ≤ τ⁻¹ * 4 ^ n :=
  (h.inverse_le hz ht i j).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) (by positivity))

theorem Greedy.norm_graph_le (h : Greedy Z τ J K) (hz : Z.PosDef) :
    ‖graph Z K‖ ≤ n * (2 : ℝ) ^ n :=
  submatrix_norm_le (h.graph_bound hz) (by positivity) Function.injective_id Function.injective_id

theorem Greedy.norm_inverse_le (h : Greedy Z τ J K) (hz : Z.PosDef) (ht : 0 < τ) :
    ‖K‖ ≤ n * (τ⁻¹ * 4 ^ n) :=
  submatrix_norm_le (h.inverse_bound hz ht) (by positivity)
    Function.injective_id Function.injective_id

omit [DecidableEq ι] in
private theorem card_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  exact_mod_cast Nat.lt_two_pow_self.le

omit [DecidableEq ι] in
theorem inverse_budget (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B) :
    8 * (n : ℝ) ^ 2 * 4 ^ n ≤ B ^ 5 := by
  have h : (n : ℝ) ≤ B := card_le_pow.trans hn
  rw [show (4 : ℝ) ^ n = ((2 : ℝ) ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  calc
    _ ≤ B * B ^ 2 * B ^ 2 := by gcongr; linarith
    _ = B ^ 5 := by ring

theorem Selected.graph_bound (h : Selected Z r τ J K) (hz : Z.PosDef)
    (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B) : ‖graph Z K‖ ≤ B ^ 4 := by
  have hcard : (n : ℝ) ≤ B := card_le_pow.trans hn
  refine (h.greedy.norm_graph_le hz).trans ?_
  calc
    _ ≤ B * B := by gcongr
    _ ≤ B ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ (by linarith) (by decide)

theorem Selected.inverse_bound (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) (hB : 16 ≤ B) (hn : (2 : ℝ) ^ n ≤ B) : ‖K‖ ≤ B ^ 5 := by
  refine ((h.large hj).norm_inverse_le hz (by norm_num)).trans ?_
  refine le_trans ?_ (inverse_budget hB hn)
  rw [inv_div, div_one, ← mul_assoc, mul_comm (n : ℝ)]
  gcongr
  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n

theorem Selected.block_bounds (h : Selected Z r (1 / 8) J K) (hz : Z.PosDef)
    (hj : J.card < r) :
    ‖(leading Z J)⁻¹‖ ≤ 8 * (n : ℝ) ^ 2 * 4 ^ n ∧
      ‖(leading Z J)⁻¹ * cross Z J‖ ≤ (n : ℝ) ^ 2 * 2 ^ n := by
  have he := h.greedy.partialInverse hz
  have hcard : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  constructor
  · rw [← he.leading_eq]
    refine (submatrix_norm_le ((h.large hj).inverse_bound hz (by norm_num)) (by positivity)
      Subtype.val_injective Subtype.val_injective).trans ?_
    rw [inv_div, div_one, ← mul_assoc, mul_comm (n : ℝ)]
    gcongr
  · rw [← norm_neg, ← he.cross_eq]
    refine (submatrix_norm_le (h.greedy.graph_bound hz) (by positivity)
      Subtype.val_injective Subtype.val_injective).trans ?_
    gcongr

end Optimlib.SchurPivot
