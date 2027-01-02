module

public import Optimlib.Analysis.PowerChargeBound
public import Optimlib.Cone.PositiveSemidefinite.CoefficientBudget

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.DenseSDP

open PowerGrid Finset Real

variable {n m L : ℕ} [NeZero n] (P : DenseSDP n m)
  {A C a p β : ℝ} {u s φ ψ q : ℕ → ℝ}

theorem coefficient_loss (ℓ : ℕ) (h : IsGrid p β L u) (hp : 1 < p)
    (ha : 0 < a) (hC : 0 < C) (hb : 0 ≤ β) (hA : β ^ p ≤ A)
    (hs : ∀ i < L, s (i+1) ≤ A * u (i+1)) (hc : Charges L p β u φ ψ q) :
    let r := 3 * ⌈C * (P.inputBits .full ℓ : ℝ) / a⌉₊
    (∑ i ∈ range L, (P.largeMatrixCount r (A - s (i+1)) : ℝ) * (φ (i+1) - φ i)) +
    (∑ i ∈ range L, (P.largeMatrixCount r (gap A p u (i+1)) : ℝ) *
      (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤ 14 * a / (3 * C * reserve p) := by
  intro r
  have hr : 0 < r := Nat.mul_pos (by decide) (Nat.ceil_pos.mpr
    (div_pos (mul_pos hC (Nat.cast_pos.mpr (P.inputBits_pos .full ℓ))) ha))
  have hA₀ := (rpow_nonneg hb _).trans hA
  refine (hc.total_le (S := univ) (w := P.matrixWeight r)
    (a := fun i => A - s i) (g := gap A p u) h hp hb hA
    (fun i hi => gap_le_sub h hA₀ hi (hs i hi)) (fun _ _ => le_rfl)
    (fun j _ => (P.matrixWeight_eq_zero_or_one_lt hr j).imp_right le_of_lt)).trans ?_
  rw [mul_div_assoc, ← div_div]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (P.sum_matrixWeight_le_of_ceil ℓ ha hC) (reserve_pos hp).le) (by norm_num)

theorem logarithmic_loss (ℓ : ℕ) {η : ℝ} (hz : 0 < log m) (hH : 0 < log (log m))
    (hη : 0 < η) (hC : 0 < C) (h : IsGrid p β L u)
    (hp : p = 1 + η * log (log m) / log m) (hp' : p ≤ 2) (hb : 0 ≤ β)
    (hA : β ^ p ≤ A) (hs : ∀ i < L, s (i+1) ≤ A * u (i+1)) (hc : Charges L p β u φ ψ q) :
    let r := 3 * ⌈C * (P.inputBits .full ℓ : ℝ) / (m / log m)⌉₊
    (∑ i ∈ range L, (P.largeMatrixCount r (A - s (i+1)) : ℝ) * (φ (i+1) - φ i)) +
    (∑ i ∈ range L, (P.largeMatrixCount r (gap A p u (i+1)) : ℝ) *
      (ψ (i+1) - ψ (i+2) + (q (i+1) - q i))) ≤ 56 * m / (3 * C * η * log (log m)) := by
  have hm : 0 < (m : ℝ) := hz.trans_le (log_le_self (Nat.cast_nonneg _))
  have hp₀ : 1 < p := hp ▸ lt_add_of_pos_right _ (by positivity)
  refine (P.coefficient_loss ℓ h hp₀ (div_pos hm hz) hC hb hA hs hc).trans ?_
  have hr := reserve_lower hp₀ hp'
  rw [show p - 1 = η * log (log m) / log m by rw [hp]; ring] at hr
  refine (div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < 3 * C * (η * log (log m) / log m / 4))
    (mul_le_mul_of_nonneg_left hr (by positivity))).trans_eq ?_
  field_simp
  ring

end Optimlib.DenseSDP
