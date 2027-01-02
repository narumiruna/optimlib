module

public import Optimlib.Cone.PositiveSemidefinite.TraceMin

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.Frobenius
open Matrix

namespace Optimlib.PairedPivot

theorem regularization {n : ℕ} [NeZero n] {Y Y₀ : SymmetricMatrix (Fin n)} {q R : ℝ}
    (hR : 4 ≤ R) (hn : 4 * (n : ℝ) ≤ R)
    (hy : Y.toMatrix.PosSemidef) (ht : Y.toMatrix.trace = 1) (hq : 0 < q) (he : ‖Y₀ - Y‖ ≤ q) :
    let H := Y₀ + (2 * q) • (1 : SymmetricMatrix (Fin n))
    H.toMatrix.PosDef ∧ ‖H - Y‖ ≤ R * q ∧ (1 : ℝ) ≤ H.toMatrix.trace := by
  intro H
  have hsub : H - Y = Y₀ - Y + (2 * q) • 1 := add_sub_right_comm _ _ _
  have hp : (H - Y).toMatrix.PosDef := by
    rw [hsub, ← SymmetricMatrix.minEigenvalue_pos_iff, SymmetricMatrix.minEigenvalue_add_smul_one]
    linarith [(abs_le.mp ((Y₀ - Y).abs_minEigenvalue_le_norm.trans he)).1]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [SymmetricMatrix.toMatrix_sub, add_sub_cancel] using hp.posSemidef_add hy
  · have hid : ‖(1 : SymmetricMatrix (Fin n))‖ ≤ n := by
      simpa using SymmetricMatrix.norm_le_trace_of_posSemidef
        (x := (1 : SymmetricMatrix (Fin n))) PosSemidef.one
    rw [hsub]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * q)]
    calc
      _ ≤ q + 2 * q * n := add_le_add he (mul_le_mul_of_nonneg_left hid (by positivity))
      _ = (1 + 2 * n) * q := by ring
      _ ≤ R * q := mul_le_mul_of_nonneg_right (by linarith) hq.le
  · simpa only [SymmetricMatrix.toMatrix_sub, trace_sub, ht, sub_nonneg] using hp.trace_pos.le

end Optimlib.PairedPivot
