/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Asymptotics Matrix Topology

namespace Optimlib.Examples

/-- The factor of two in the second derivative cancels the Taylor denominator. -/
theorem quadraticForm_line_model {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Q : QuadraticForm ℝ E) (x d : E) (t : ℝ) :
    Q (x + t • d) = Q x + t * fderiv ℝ Q x d + t ^ 2 * Q d := by
  rw [quadraticMap_taylor_two_line, directionalSecond_quadraticMap,
    smul_smul, div_mul_cancel₀ _ two_ne_zero, smul_eq_mul, smul_eq_mul]

/-- Taylor's formula uses the original matrix on the diagonal, even without symmetry. -/
theorem matrix_line_taylor {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x d : ι → ℝ) :
    let f := fun y => (y ⬝ᵥ A *ᵥ y) / 2
    (fun t : ℝ => f (x + t • d) - (f x + t * fderiv ℝ f x d +
      (t ^ 2 / 2) * (d ⬝ᵥ A *ᵥ d))) =o[𝓝 0] fun t => t ^ 2 := by
  classical
  intro f
  have hf : ContDiff ℝ 2 f := by
    unfold f
    rw [half_dotProduct_mulVec_eq]
    exact contDiff_quadraticMap _
  simpa only [f, directionalSecond_half_dotProduct_mulVec, smul_eq_mul] using
    isLittleO_taylor_two_line (hf.contDiffAt (x := x)) d

/-- For the identity matrix the Hessian is the dot product. -/
theorem identity_matrix_hessian (x u v : Fin 2 → ℝ) :
    fderiv ℝ (fderiv ℝ (fun y => (y ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) / 2)) x u v =
      u ⬝ᵥ v := by
  rw [fderiv_fderiv_half_dotProduct_mulVec_of_isSymm isSymm_one, one_mulVec]

/-- The mixed derivative formula with the original matrix fails already in dimension two. -/
theorem not_matrix_hessian_unrestricted :
    ¬ ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ),
      fderiv ℝ (fderiv ℝ (fun y => (y ⬝ᵥ A *ᵥ y) / 2)) 0 u v = u ⬝ᵥ A *ᵥ v := by
  obtain ⟨A, u, v, _, h⟩ := exists_fderiv_fderiv_half_dotProduct_mulVec_ne
  exact fun hall => h (hall A u v)

end Optimlib.Examples

#print axioms Optimlib.directionalSecond
#print axioms Optimlib.directionalSecond_apply
#print axioms Optimlib.iteratedDeriv_two_line
#print axioms Optimlib.isLittleO_taylor_two_line
#print axioms Optimlib.contDiff_quadraticMap
#print axioms Optimlib.fderiv_quadraticMap
#print axioms Optimlib.fderiv_fderiv_quadraticMap
#print axioms Optimlib.directionalSecond_quadraticMap
#print axioms Optimlib.quadraticMap_taylor_two_line
#print axioms Optimlib.half_dotProduct_mulVec_eq
#print axioms Optimlib.fderiv_fderiv_half_dotProduct_mulVec
#print axioms Optimlib.fderiv_fderiv_half_dotProduct_mulVec_of_isSymm
#print axioms Optimlib.directionalSecond_half_dotProduct_mulVec
#print axioms Optimlib.exists_fderiv_fderiv_half_dotProduct_mulVec_ne
#print axioms Optimlib.Examples.quadraticForm_line_model
#print axioms Optimlib.Examples.matrix_line_taylor
#print axioms Optimlib.Examples.identity_matrix_hessian
#print axioms Optimlib.Examples.not_matrix_hessian_unrestricted
