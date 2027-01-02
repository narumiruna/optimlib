module

public import Optimlib.Analysis.GramEnergy
public import Optimlib.Cone.PositiveSemidefinite.TraceMin

@[expose] public section

set_option autoImplicit false

open scoped MatrixOrder RealInnerProductSpace Matrix.Norms.L2Operator

namespace Optimlib

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem frobenius_sq_le_opNorm_mul_trace {A B : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (open scoped Matrix.Norms.Frobenius in ‖A * B‖ ^ 2) ≤ ‖A‖ * (A * B).trace * B.trace := by
  obtain ⟨X, hx⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  obtain ⟨Y, hy⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  have hxy : (open scoped Matrix.Norms.Frobenius in ‖X * star Y‖ ^ 2) = (A * B).trace := by
    refine (show _ = (X * star Y * star (X * star Y)).trace from Matrix.frobenius_norm_sq_eq_trace _).trans ?_
    rw [star_mul, star_star, ← Matrix.mul_assoc,
      Matrix.mul_assoc X, ← hy, Matrix.trace_mul_cycle, ← hx]
  have hb : (open scoped Matrix.Norms.Frobenius in ‖Y‖ ^ 2) = B.trace := by
    refine (show _ = (Y * star Y).trace from Matrix.frobenius_norm_sq_eq_trace _).trans ?_
    rw [Matrix.trace_mul_comm, ← hy]
  have ha : ‖star X‖ ^ 2 = ‖A‖ := by rw [CStarRing.norm_sq', star_star, ← hx]
  have h := opNorm_mul_frobenius_le (star X) (X * B)
  rw [← Matrix.mul_assoc, ← hx] at h
  rw [← ha, ← hxy, ← hb, mul_assoc, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (open scoped Matrix.Norms.Frobenius in norm_nonneg (A * B))
    (h.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))) _
  rw [hy, ← Matrix.mul_assoc]
  exact Matrix.frobenius_norm_mul _ _

namespace SymmetricMatrix

variable [Nonempty ι] {X Y : SymmetricMatrix ι} {δ τ : ℝ}

theorem norm_product_le_of_shift (hδ : 0 ≤ δ) (hd : δ ≤ τ)
    (hx : -δ ≤ X.minEigenvalue) (hy : Y.toMatrix.PosSemidef) (ht : Y.toMatrix.trace = 1)
    (hp : (‖X.toMatrix‖ + δ) * (⟪X, Y⟫ + δ) ≤ τ ^ 2) :
    (open scoped Matrix.Norms.Frobenius in ‖X.toMatrix * Y.toMatrix‖) ≤ 2 * τ := by
  let Z := X + δ • (1 : SymmetricMatrix ι)
  have hz : Z.toMatrix.PosSemidef := by
    simpa only [neg_smul, sub_neg_eq_add] using (X.le_minEigenvalue_iff _).mp hx
  have hu : ⟪(1 : SymmetricMatrix ι), Y⟫ = 1 := by
    rw [inner_eq_trace, toMatrix_one, Matrix.one_mul, ht]
  have hZ : ‖Z.toMatrix‖ ≤ ‖X.toMatrix‖ + δ := by
    simp only [Z, toMatrix_add, toMatrix_smul, toMatrix_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_one, Real.norm_of_nonneg hδ, mul_one]
  have h₁ : (open scoped Matrix.Norms.Frobenius in ‖Z.toMatrix * Y.toMatrix‖) ≤ τ := by
    refine le_of_sq_le_sq ((frobenius_sq_le_opNorm_mul_trace hz hy).trans ?_) (hδ.trans hd)
    rw [ht, mul_one]
    refine (mul_le_mul_of_nonneg_right hZ (trace_mul_nonneg_of_posSemidef hz hy)).trans ?_
    rwa [← inner_eq_trace, show ⟪Z, Y⟫ = ⟪X, Y⟫ + δ by
      rw [show Z = X + δ • 1 from rfl, inner_add_left, real_inner_smul_left, hu, mul_one]]
  have h₂ : ‖Y‖ ≤ 1 := (Y.norm_le_inner_one_of_posSemidef hy).trans_eq hu
  have he : X.toMatrix * Y.toMatrix = Z.toMatrix * Y.toMatrix - δ • Y.toMatrix := by
    simp only [Z, toMatrix_add, toMatrix_smul, toMatrix_one, Matrix.add_mul, Matrix.smul_mul,
      Matrix.one_mul, add_sub_cancel_right]
  open scoped Matrix.Norms.Frobenius in
    rw [he, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add h₁ ?_)
    rw [norm_smul, Real.norm_of_nonneg hδ, ← norm_eq_frobenius]
    exact (mul_le_of_le_one_right hδ h₂).trans hd

end SymmetricMatrix

end Optimlib
