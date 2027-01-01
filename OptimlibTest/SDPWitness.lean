import Optimlib

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

namespace Optimlib.Examples.SDPWitness

variable {n m : ℕ} [NeZero n]

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)

theorem top (A : S →L[ℝ] V) (b : V) (c : S) :
    sdpPrimalMarginOn A b ⊤ = sdpPrimalMargin A b ∧
    sdpDualMarginOn A c ⊤ = sdpDualMargin A c := by
  simp [sdpPrimalMarginOn, sdpPrimalMargin, sdpDualMarginOn, sdpDualMargin]

theorem bottom_dual (A : S →L[ℝ] V) (c : S) : sdpDualMarginOn A c ⊥ = c.minEigenvalue := by
  obtain ⟨⟨t, x⟩, ⟨hx, ht, hn⟩, he⟩ := (isGreatest_sdpDualMarginOn A c ⊥).1
  have hx' : x = 0 := hx
  subst x
  have ht' : t = 1 := by simpa [Prod.norm_def, Real.norm_of_nonneg ht, max_eq_left ht] using hn
  simpa [ht'] using he.symm

theorem primal_witness (a : Fin m → S) (b : V) (E : Submodule ℝ V)
    (hE : E ≠ ⊥) {B : ℝ} (hB : 16 ≤ B) (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hl : -(B ^ 56)⁻¹ ≤ sdpPrimalMarginOn (rowMap a) b E)
    (hu : sdpPrimalMargin (rowMap a) b ≤ (B ^ 56)⁻¹) :
    ∃ x ∈ E, ∃ (Y : S) (u : ℝ), ‖x.ofLp‖ = 1 ∧ 0 ≤ u ∧ Y.toMatrix.PosSemidef ∧
      ⟪(1 : S), Y⟫ = 1 ∧ ∑ i, |rowMap a Y i - u * b i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹ ∧
      ((rowMap a).adjoint x + (B ^ 48)⁻¹ • (1 : S)).toMatrix.PosDef ∧
      ⟪(rowMap a).adjoint x + (B ^ 48)⁻¹ • (1 : S), Y⟫ ≤ 2 * (B ^ 48)⁻¹ :=
  exists_sdpPrimalMarginOn_normalized_witness hE hB
    (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le ha hy) hb hl hu

theorem dual_witness (a : Fin m → S) (c : S) (E : Submodule ℝ V)
    {B : ℝ} (hB : 16 ≤ B) (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B)
    (hc : c.minEigenvalue ≤ -B⁻¹) (hl : -(B ^ 56)⁻¹ ≤ sdpDualMarginOn (rowMap a) c E)
    (hu : sdpDualMargin (rowMap a) c ≤ (B ^ 56)⁻¹) :
    ∃ x ∈ E, ∃ (Y : S) (t : ℝ), ‖x.ofLp‖ = 1 ∧ 0 ≤ t ∧ Y.toMatrix.PosSemidef ∧
      ⟪(1 : S), Y⟫ = 1 ∧ ∑ i, |rowMap a Y i| ≤ 4 * B ^ 2 * (B ^ 56)⁻¹ ∧
      (t • c + (rowMap a).adjoint x + (B ^ 48)⁻¹ • (1 : S)).toMatrix.PosDef ∧
      ⟪t • c + (rowMap a).adjoint x + (B ^ 48)⁻¹ • (1 : S), Y⟫ ≤ 2 * (B ^ 48)⁻¹ :=
  exists_sdpDualMarginOn_normalized_witness hB
    (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le ha hy) hc hl hu

end Optimlib.Examples.SDPWitness

#print axioms Optimlib.SymmetricMatrix.upper
#print axioms Optimlib.SymmetricMatrix.upper_apply
#print axioms Optimlib.SymmetricMatrix.upper_symm_apply
#print axioms Optimlib.SymmetricMatrix.coef
#print axioms Optimlib.SymmetricMatrix.coef_apply
#print axioms Optimlib.SymmetricMatrix.coef_apply_mk
#print axioms Optimlib.SymmetricMatrix.coef_symm_apply
#print axioms Optimlib.SymmetricMatrix.inner_upper_coef
#print axioms Optimlib.SymmetricMatrix.inner_upper_coef_eq_trace
#print axioms Optimlib.SymmetricMatrix.norm_le_norm_coef
#print axioms Optimlib.SymmetricMatrix.norm_coef_le
#print axioms Optimlib.SymmetricMatrix.norm_coef_symm_le
#print axioms Optimlib.SymmetricMatrix.one_div_sqrt_card_le_norm_of_trace_eq_one
#print axioms Optimlib.SymmetricMatrix.one_div_sqrt_card_le_norm_coef_of_trace_eq_one
#print axioms Optimlib.SymmetricMatrix.exists_one_div_card_le_diag_of_trace_eq_one
#print axioms Optimlib.SymmetricMatrix.one_div_two_mul_card_le_diag_of_norm_sub_le
#print axioms Optimlib.exists_sdpPrimalMargin_minimizer
#print axioms Optimlib.exists_sdpDualMargin_minimizer
#print axioms Optimlib.sdpPrimalMargin_product_le
#print axioms Optimlib.sdpDualMargin_product_le
#print axioms Optimlib.sum_abs_le_mul_trace_of_opNorm_sum_le
#print axioms Optimlib.sdpPrimalMargin_trace_lower_bound
#print axioms Optimlib.sdpDualMargin_norm_lower_bound
#print axioms Optimlib.sdpMargin_normalized_witness
#print axioms Optimlib.sdpMargin_normalized_cross_le
#print axioms Optimlib.sdpMargin_normalized_residual_le
#print axioms Optimlib.sdpMargin_normalized_product_le
#print axioms Optimlib.sdpPrimalMarginOn
#print axioms Optimlib.sdpDualMarginOn
#print axioms Optimlib.isGreatest_sdpPrimalMarginOn
#print axioms Optimlib.isGreatest_sdpDualMarginOn
#print axioms Optimlib.sdpPrimalMarginOn_le
#print axioms Optimlib.sdpDualMarginOn_le
#print axioms Optimlib.exists_sdpPrimalMarginOn_witnesses
#print axioms Optimlib.exists_sdpDualMarginOn_witnesses
#print axioms Optimlib.exists_sdpPrimalMarginOn_normalized_witness
#print axioms Optimlib.exists_sdpDualMarginOn_normalized_witness
#print axioms Optimlib.Examples.SDPWitness.top
#print axioms Optimlib.Examples.SDPWitness.bottom_dual
#print axioms Optimlib.Examples.SDPWitness.primal_witness
#print axioms Optimlib.Examples.SDPWitness.dual_witness
