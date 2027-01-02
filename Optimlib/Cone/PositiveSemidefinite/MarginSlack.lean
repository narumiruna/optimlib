module

public import Optimlib.Cone.PositiveSemidefinite.MarginPair

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {n m : ℕ} [NeZero n] {D ε : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
variable {A : SymmetricMatrix (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {b x : EuclideanSpace ℝ (Fin m)} {c Y : SymmetricMatrix (Fin n)}

theorem PrimalMarginPair.slack_le (h : PrimalMarginPair A b x Y)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * D))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ D * ⟪(1 : S), Z⟫)
    (hb : D⁻¹ ≤ ‖b.ofLp‖) (hf : |sdpPrimalMargin A b| ≤ ε) :
    -(2 * D ^ 2 * ε) ≤ (A.adjoint x).minEigenvalue ∧ ⟪A.adjoint x, Y⟫ ≤ 8 * D ^ 2 * ε := by
  obtain ⟨Z, u, hZ, hu, ht, hr, hν, rfl⟩ := h.2.2
  obtain ⟨hm, hb'⟩ := le_min_iff.mp ((abs_le.mp hf).1.trans_eq h.2.1.symm)
  have hr' := hr.le.trans (max_le (le_of_abs_le hf) hε)
  have hl := sdpPrimalMargin_trace_lower_bound hD hε' hA hb hZ hu ht hr'
  have hp : ⟪A.adjoint x + ε • (1 : S), Z⟫ ≤ 2 * ε := by
    simpa using sdpPrimalMargin_product_le (A' := A) h.norm_eq_one.le (neg_le_neg_iff.mp hb') hu ht hr'
  have h₁ : 1 ≤ 2 * D ^ 2 := one_le_mul_of_one_le_of_one_le one_le_two (one_le_pow₀ hD)
  refine ⟨(neg_le_neg (le_mul_of_one_le_left hε h₁)).trans hm, ?_⟩
  rw [inner_add_left, real_inner_smul_left] at hp
  have hi : ⟪(1 : S), Z⟫⁻¹ ≤ 4 * D ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hν, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  rw [real_inner_smul_right]
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (mul_nonneg hε hν.le)).trans hp)
    (inv_nonneg.mpr hν.le)).trans ?_
  exact (mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2 * ε)).trans_eq (by ring)

theorem DualMarginPair.exists_slack (h : DualMarginPair A c x Y)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * D))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ D * ⟪(1 : S), Z⟫)
    (hc : c.minEigenvalue ≤ -D⁻¹) (hf : |sdpDualMargin A c| ≤ ε) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 2 * D ^ 2 ∧
      -(2 * D ^ 2 * ε) ≤ (t • c + A.adjoint x).minEigenvalue ∧
      ⟪t • c + A.adjoint x, Y⟫ ≤ 8 * D ^ 2 * ε := by
  obtain ⟨t, v, ht, hv, he, hμ, rfl⟩ := h.2.2.2
  have hm := (abs_le.mp hf).1.trans_eq he.symm
  have hr := h.2.2.1.le.trans (max_le (le_of_abs_le hf) hε)
  have hl := sdpDualMargin_norm_lower_bound hD hε' hA hc ht hv hm
  have hi : ‖v.ofLp‖⁻¹ ≤ 2 * D ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hμ, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hl
  have hp : ⟪t • c + A.adjoint v + ε • (1 : S), Y⟫ ≤ 2 * ε := by
    simpa using sdpDualMargin_product_le (A' := A) (x := v) ht hv.le h.2.1 hr
  have ht₁ : t ≤ 1 := (le_abs_self _).trans ((le_max_left ‖t‖ ‖v.ofLp‖).trans_eq hv)
  refine ⟨‖v.ofLp‖⁻¹ * t, by positivity, (mul_le_of_le_one_right (by positivity) ht₁).trans hi, ?_⟩
  rw [map_smul, ← smul_smul, ← smul_add]
  constructor
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hμ.le)).trans
      (SymmetricMatrix.mul_le_minEigenvalue_smul _ (inv_nonneg.mpr hμ.le)))
    rw [mul_neg]
    exact neg_le_neg (mul_le_mul_of_nonneg_right hi hε)
  rw [inner_add_left, real_inner_smul_left, h.2.1, mul_one] at hp
  rw [real_inner_smul_left]
  refine (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right hε).trans hp)
    (inv_nonneg.mpr hμ.le)).trans ?_
  have := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ 2 * ε)
  linarith only [this, mul_nonneg (sq_nonneg D) hε]

end Optimlib
