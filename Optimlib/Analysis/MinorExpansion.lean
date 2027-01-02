module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Hom.PowersetCard
import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open exteriorPower Matrix Set.powersetCard

/-- Hua, mathlib4 #44757; CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet. -/
theorem det_mul_sum_minors {R ι : Type*} [CommRing R] [LinearOrder ι] [Fintype ι]
    {j : ℕ} (A : Matrix (Fin j) ι R) (B : Matrix ι (Fin j) R) :
    (A * B).det = ∑ s : Set.powersetCard ι j,
      (A.submatrix id (ofFinEmbEquiv.symm s)).det * (B.submatrix (ofFinEmbEquiv.symm s) id).det := by
  let e := Pi.basisFun R ι
  let t : Fin j → Module.Dual R (ι → R) := fun k => ∑ l, B l k • LinearMap.proj l
  have ht (x : ι → R) (k) : t k x = ∑ l, x l * B l k := by
    simp [t, LinearMap.sum_apply, mul_comm]
  let F := pairingDual R (ι → R) j (ιMulti R j t)
  have he (v : Fin j → ι → R) : F (ιMulti R j v) = (Matrix.of v * B).det := by
    unfold F
    rw [pairingDual_ιMulti_ιMulti]
    congr 1
    ext i k
    exact ht _ _
  change (Matrix.of (fun i => A i) * B).det = _
  rw [← he, ← (e.exteriorPower j).sum_repr (ιMulti R j fun i => A i), map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, basis_repr_apply, ιMultiDual_apply_ιMulti, basis_apply, ιMulti_family, he]
  congr 2
  ext i k
  simp [Matrix.mul_apply, e, Pi.single_apply, ite_mul]

end Optimlib
