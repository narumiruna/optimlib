module

public import Optimlib.Analysis.LatticeIndex
public import Optimlib.Analysis.RationalSubspace
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

variable {ι : Type*} {e : ℕ} {E : Submodule ℝ (ι → ℝ)}

noncomputable def labelProjection (E : Submodule ℝ (ι → ℝ)) (p : Fin e → ι) :
    integerLattice E →ₗ[ℤ] (Fin e → ℤ) :=
  (LinearMap.funLeft ℤ ℤ p).comp (integerLattice E).subtype

theorem labelProjection_injective (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι)
    (hp : (Matrix.of fun i j => (b i).val (p j)).det ≠ 0) :
    Function.Injective (labelProjection E p) :=
  LinearMap.injective_of_linearIndependent b.span_eq
    (Matrix.linearIndependent_rows_of_det_ne_zero hp)

theorem labelProjection_index (b : Basis (Fin e) ℤ (integerLattice E)) (p : Fin e → ι) :
    latticeIndex (LinearMap.range (labelProjection E p)) =
      (Matrix.of fun i j => (b i).val (p j)).det.natAbs := by
  by_cases hi : Function.Injective (labelProjection E p)
  · rw [← Matrix.det_transpose]
    exact (Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin e)) _
      (b.map (LinearEquiv.ofInjective _ hi))).symm
  rw [not_ne_iff.mp (mt (labelProjection_injective b p) hi), Int.natAbs_zero]
  by_contra h
  have hr := (Submodule.finiteQuotient_iff (labelProjection E p).range).mp
    (Nat.finite_of_card_ne_zero h)
  apply hi
  apply LinearMap.injective_of_linearIndependent b.span_eq
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Set.range_comp,
    ← Submodule.map_span, b.span_eq, Submodule.map_top, hr, finrank_pi]

end Optimlib.RationalSubspace
