module

public import Optimlib.Analysis.RecordBudget
public import Optimlib.Analysis.RecordScale
public import Optimlib.Analysis.RecordSchedule
public import Optimlib.Cone.PositiveSemidefinite.Coefficients
public import Optimlib.Cone.PositiveSemidefinite.DenseMargin
public import Optimlib.Cone.PositiveSemidefinite.MarginPair
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.DenseSDP

open Real RecordPrecision SymmetricMatrix
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {n m ℓ : ℕ} {B C ξ : ℝ} (P : DenseSDP n m)

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "N" => inputBits P GridNoise.full ℓ
local notation "R" => (2 : ℝ) ^ bits m N C
local notation "T" => horizon m B ξ
local notation "ε" => ((2 : ℝ) ^ precision m N B C ξ)⁻¹

def RecordCases (ℓ : ℕ) (B C ξ : ℝ) (x : V) (Y : S) : Prop :=
  ProfileRecord.Alternatives ((2 : ℝ) ^ ℓ) ((2 : ℝ) ^ bits m (P.inputBits .full ℓ) C)
    B (log (log m)) (log m) (exponent m) (ξ * m) (horizon m B ξ) x (coef Y)

variable [NeZero m]

theorem record_bounds (ℓ : ℕ) (hp : Parameters m B C ξ) :
    Bounds m (P.inputBits .full ℓ) B C ξ :=
  bounds (Nat.cast_pos.mpr (NeZero.pos m)) hp.loglog hp.cost hp.small hp.base
    (by linarith only [hp.budget]) (Nat.cast_le.mpr (P.dimensions_le.2.trans (P.denseBits_le .full ℓ)))

theorem record_cases (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    {x : V} {Y : S} (hx : ‖x.ofLp‖ = 1) (hY : Y.toMatrix.trace = 1) :
    P.RecordCases ℓ B C ξ x Y := by
  have hb := P.record_bounds ℓ hp
  have hr : 3 * (N : ℝ) / m ≤ (bits m N C : ℝ) := by
    refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m)) hb.bits_lower
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) hp.base) (Nat.cast_nonneg _)
  have hN : m * (n * (n + 1) / 2) * ℓ ≤ N := by rw [inputBits_full]; omega
  obtain ⟨hW, hR, hscale, hν, hzero⟩ := scale_bounds hn (NeZero.pos m) hd hw
    (mul_le_mul_of_nonneg_right hp.small (Nat.cast_nonneg m)) hr hN
  have hnorm : 1 / √(n : ℝ) ≤ ‖x‖ := calc
    _ ≤ 1 := div_le_self zero_le_one (one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega)))
    _ = ‖x.ofLp‖ := hx.symm
    _ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr (PiLp.norm_apply_le x)
  have hc := one_div_sqrt_card_le_norm_coef_of_trace_eq_one hY
  rw [Fintype.card_fin] at hc
  exact ProfileRecord.alternatives hW hR hscale hp.cost hν (hzero _ hnorm) (hzero _ hc)
    hp.budget hp.loglog hb.log_pos le_rfl hb.exponent_gt_one hb.exponent_le_two (Nat.le_ceil _)

variable [NeZero n]

local notation "D" => (2 : ℝ) ^ (10 * N)
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)

theorem primal_record (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ) (hb : P.b ≠ 0)
    (u : Draw .full n m ℓ) (hf : |sdpPrimalMargin A[u] P.rhs| ≤ ε) :
    ∃ x Y, PrimalMarginPair A[u] P.rhs x Y ∧ P.RecordCases ℓ B C ξ x Y ∧
      ∃ v : ℝ, 0 ≤ v ∧ ∑ i, |A[u] Y i - v * P.rhs i| ≤ ((R) ^ T)⁻¹ := by
  obtain ⟨hD, -, -, -, ha, -, hmin, -⟩ := P.full_grid_data_bounds ℓ
  have h₁ : 1 ≤ D := by linarith only [hD]
  have hN := P.inputBits_pos .full ℓ
  have hq := (P.record_bounds ℓ hp).budget hp
  have ht := hq.tolerance hN
  have hA := fun (Z : S) (hz : Z.toMatrix.PosSemidef) =>
    sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hz
  obtain ⟨x, Y, h, hx, hY⟩ := exists_primalMarginPair (A := A[u]) h₁ (by positivity) ht
    hA (hmin hb) hf
  obtain ⟨v, hv, hr⟩ := h.residual_le h₁ (by positivity) ht hA (hmin hb) hf
  exact ⟨x, Y, h, P.record_cases hn hd hw hp hx hY, v, hv, hr.trans (hq.residual hN)⟩

theorem dual_record (hn : 2 ≤ n) (hd : m < n * (n + 1) / 2)
    (hw : (n : ℝ) ^ 100000 ≤ (2 : ℝ) ^ ℓ) (hp : Parameters m B C ξ)
    (hc : ¬ P.cost.toMatrix.PosSemidef) (u : Draw .full n m ℓ)
    (hf : |sdpDualMargin A[u] P.cost| ≤ ε) :
    ∃ x Y, DualMarginPair A[u] P.cost x Y ∧ P.RecordCases ℓ B C ξ x Y ∧
      ∑ i, |A[u] Y i| ≤ ((R) ^ T)⁻¹ := by
  obtain ⟨hD, -, -, -, ha, -, -, hgap⟩ := P.full_grid_data_bounds ℓ
  have h₁ : 1 ≤ D := by linarith only [hD]
  have hN := P.inputBits_pos .full ℓ
  have hq := (P.record_bounds ℓ hp).budget hp
  obtain ⟨x, Y, h, hx, hY⟩ := exists_dualMarginPair (A := A[u]) h₁ (by positivity) (hq.tolerance hN)
    (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hz) (hgap hc) hf
  exact ⟨x, Y, h, P.record_cases hn hd hw hp hx hY,
    (h.residual_le h₁ (by positivity) hf).trans (hq.residual hN)⟩

variable {u u' : Draw .full n m ℓ} {x x' : EuclideanSpace ℝ (Fin m)}
  {Y Y' : SymmetricMatrix (Fin n)} {a b q : ℝ}

theorem primal_record_cross (hp : Parameters m B C ξ) (hb : P.b ≠ 0)
    (hf : |sdpPrimalMargin A[u] P.rhs| ≤ ε) (hf' : |sdpPrimalMargin A[u'] P.rhs| ≤ ε)
    (h : PrimalMarginPair A[u] P.rhs x Y) (h' : PrimalMarginPair A[u'] P.rhs x' Y')
    (ha : ((R) ^ T)⁻¹ ≤ a) (hb' : ((R) ^ T)⁻¹ ≤ b) (hq : q ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ m) :
    ⟪x', (A[u] - A[u']) Y⟫ / (a * b) * q ^ 2 ≤ ((D) ^ 34)⁻¹ := by
  obtain ⟨hD, -, -, hw, hA, -, hmin, -⟩ := P.full_grid_data_bounds ℓ
  have hN := P.inputBits_pos .full ℓ
  have hbits := (P.record_bounds ℓ hp).budget hp
  exact hbits.cross hN ha hb' (hq.trans hw) (h.cross_le h' (by linarith only [hD])
    (by positivity) (hbits.tolerance hN) (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le
      (hA u) hz) (hmin hb) hf hf')

theorem dual_record_cross (hp : Parameters m B C ξ) (hc : ¬ P.cost.toMatrix.PosSemidef)
    (hf : |sdpDualMargin A[u] P.cost| ≤ ε) (hf' : |sdpDualMargin A[u'] P.cost| ≤ ε)
    (h : DualMarginPair A[u] P.cost x Y) (h' : DualMarginPair A[u'] P.cost x' Y')
    (ha : ((R) ^ T)⁻¹ ≤ a) (hb' : ((R) ^ T)⁻¹ ≤ b) (hq : q ^ 2 ≤ ((2 : ℝ) ^ ℓ) ^ m) :
    ⟪x', (A[u] - A[u']) Y⟫ / (a * b) * q ^ 2 ≤ ((D) ^ 34)⁻¹ := by
  obtain ⟨hD, -, -, hw, hA, -, -, hgap⟩ := P.full_grid_data_bounds ℓ
  have hN := P.inputBits_pos .full ℓ
  have hbits := (P.record_bounds ℓ hp).budget hp
  exact hbits.cross hN ha hb' (hq.trans hw) (h.cross_le h' (by linarith only [hD])
    (by positivity) (hbits.tolerance hN) (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le
      (hA u') hz) (hgap hc) hf hf')

end Optimlib.DenseSDP
