module

public import Optimlib.Cone.PositiveSemidefinite.StageMatrix
public import Optimlib.Cone.PositiveSemidefinite.DenseRecord
import Optimlib.Cone.PositiveSemidefinite.CoefficientPrecision
import Optimlib.Cone.PositiveSemidefinite.ComplementarityBound
import Optimlib.Cone.PositiveSemidefinite.MarginSlack

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RecordPrecision

theorem Budget.product {N r T q : ℕ} (h : Budget N r T q) :
    ((2 : ℝ) ^ (10 * N)) ^ 10 * (2 ^ q)⁻¹ ≤ (((2 ^ r) ^ T)⁻¹) ^ 2 := by
  rw [← pow_mul, ← pow_mul, inv_pow, ← pow_mul, mul_inv_le_iff₀ (by positivity),
    inv_mul_eq_div, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by have := h.lower; have := h.upper; omega)

end Optimlib.RecordPrecision

namespace Optimlib.DenseSDP

open RecordPrecision SymmetricMatrix Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

variable {n m ℓ r T q : ℕ} [NeZero n] [NeZero m] (P : DenseSDP n m)

local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "S" => SymmetricMatrix (Fin n)
local notation "N" => inputBits P GridNoise.full ℓ
local notation "D" => (2 : ℝ) ^ (10 * N)
local notation "τ" => (((2 : ℝ) ^ r) ^ T)⁻¹
local notation "ε" => ((2 : ℝ) ^ q)⁻¹
local notation "A[" u "]" => rowMap (sample P GridNoise.full u)

variable {u : Draw .full n m ℓ} {x : EuclideanSpace ℝ (Fin m)}
  {Y : SymmetricMatrix (Fin n)} {t : ℝ}

structure SlackBounds (u : Draw .full n m ℓ) (x : V) (Y : S) (t : ℝ) (r T : ℕ) : Prop where
  nonneg : 0 ≤ t
  bounded : t ≤ 2 * (D) ^ 2
  lower : -(((2 : ℝ) ^ r) ^ T)⁻¹ ≤ (P.slack u t x).minEigenvalue
  product : (open scoped Matrix.Norms.Frobenius in ‖(P.slack u t x).toMatrix * Y.toMatrix‖) ≤
    2 * (((2 : ℝ) ^ r) ^ T)⁻¹

private theorem slack_norm (hx : ‖x.ofLp‖ = 1) (ht : 0 ≤ t) (ht' : t ≤ 2 * (D) ^ 2) :
    ‖(P.slack u t x).toMatrix‖ ≤ 3 * (D) ^ 3 := by
  have hd : 1 ≤ D := one_le_pow₀ one_le_two
  have hc := (P.cost_opNorm_le ℓ).trans (show ((2 : ℝ) ^ N) ^ 2 ≤ D by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_two (by omega))
  obtain ⟨-, -, -, -, hsum, -⟩ := P.full_grid_data_bounds ℓ
  have he : (A[u].adjoint x).toMatrix = ∑ i, x i • (P.sample .full u i).toMatrix := by
    rw [adjoint_rowMap_apply]
    exact Submodule.coe_sum _ _ _
  rw [slack, toMatrix_add, toMatrix_smul, he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg ht]
  have hv : ‖∑ i, x i • (P.sample .full u i).toMatrix‖ ≤ D := by
    refine (norm_sum_le _ _).trans (le_trans ?_ (hsum u))
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((norm_le_pi_norm x.ofLp i).trans_eq hx)
  linarith only [mul_le_mul ht' hc (norm_nonneg _) (by positivity), hv,
    le_self_pow₀ hd (by decide : (3 : ℕ) ≠ 0)]

private theorem slack_bounds (h : Budget N r T q) (hx : ‖x.ofLp‖ = 1) (ht : 0 ≤ t)
    (ht' : t ≤ 2 * (D) ^ 2) (hy : Y.toMatrix.PosSemidef) (htr : Y.toMatrix.trace = 1)
    (hs : -(2 * (D) ^ 2 * ε) ≤ (P.slack u t x).minEigenvalue)
    (hu : ⟪P.slack u t x, Y⟫ ≤ 8 * (D) ^ 2 * ε) : P.SlackBounds u x Y t r T := by
  let δ := 2 * (D) ^ 2 * ε
  have hδ : δ ≤ τ := by
    refine le_trans ?_ (h.residual (P.inputBits_pos .full ℓ))
    unfold δ
    gcongr
    norm_num
  have h₁ : τ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ one_le_two))
  have hD := (P.full_grid_data_bounds ℓ).1
  have hd : 1 ≤ D := by linarith only [hD]
  refine ⟨ht, ht', (neg_le_neg hδ).trans hs, norm_product_le_of_shift (by positivity) hδ hs hy htr ?_⟩
  have hh : ‖(P.slack u t x).toMatrix‖ + δ ≤ 4 * (D) ^ 3 := by
    linarith only [P.slack_norm (u := u) hx ht ht', hδ, h₁, one_le_pow₀ (n := 3) hd]
  have h₂ : ⟪P.slack u t x, Y⟫ + δ ≤ 10 * (D) ^ 2 * ε := by unfold δ; linarith only [hu]
  have h₃ : 40 ≤ (D) ^ 5 := by
    exact le_trans (by norm_num : (40 : ℝ) ≤ 16 ^ 5) (pow_le_pow_left₀ (by norm_num) hD _)
  calc
    _ ≤ (4 * (D) ^ 3) * (10 * (D) ^ 2 * ε) :=
      (mul_le_mul_of_nonneg_left h₂ (by unfold δ; positivity)).trans
        (mul_le_mul_of_nonneg_right hh (by positivity))
    _ = (40 * (D) ^ 5) * ε := by ring
    _ ≤ ((D) ^ 5 * (D) ^ 5) * ε := by gcongr
    _ = (D) ^ 10 * ε := by ring
    _ ≤ _ := h.product

theorem primal_slack (h : Budget N r T q) (hb : P.b ≠ 0)
    (hf : |sdpPrimalMargin A[u] P.rhs| ≤ ε) (hxy : PrimalMarginPair A[u] P.rhs x Y) :
    P.SlackBounds u x Y 0 r T := by
  obtain ⟨hD, -, -, -, ha, -, hmin, -⟩ := P.full_grid_data_bounds ℓ
  obtain ⟨hs, hu⟩ := hxy.slack_le (by linarith only [hD] : 1 ≤ D) (by positivity)
    (h.tolerance (P.inputBits_pos .full ℓ)) (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le
      (ha u) hz) (hmin hb) hf
  apply P.slack_bounds h hxy.norm_eq_one le_rfl (by positivity) hxy.posSemidef hxy.trace_eq_one
  · simpa only [slack, zero_smul, zero_add] using hs
  · simpa only [slack, zero_smul, zero_add] using hu

theorem dual_slack (h : Budget N r T q) (hc : ¬ P.cost.toMatrix.PosSemidef)
    (hf : |sdpDualMargin A[u] P.cost| ≤ ε) (hxy : DualMarginPair A[u] P.cost x Y) :
    ∃ t, P.SlackBounds u x Y t r T := by
  obtain ⟨hD, -, -, -, ha, -, -, hgap⟩ := P.full_grid_data_bounds ℓ
  obtain ⟨t, ht, ht', hs, hu⟩ := hxy.exists_slack (by linarith only [hD] : 1 ≤ D)
    (by positivity) (h.tolerance (P.inputBits_pos .full ℓ))
    (fun _ hz => sum_abs_le_mul_trace_of_opNorm_sum_le (ha u) hz) (hgap hc) hf
  exact ⟨t, P.slack_bounds h hxy.norm_eq_one ht ht' hxy.posSemidef hxy.trace_eq_one hs hu⟩

end Optimlib.DenseSDP
