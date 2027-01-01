import Optimlib

set_option autoImplicit false

open Module Optimlib.RationalSubspace

namespace Optimlib.Examples.RationalSubspace

theorem zero_height (p : ℕ) : height (⊥ : Submodule ℝ (Fin p → ℝ)) = 1 := by
  have hz := finrank_coordinate (∅ : Finset (Fin p))
  rw [Finset.card_empty, Submodule.finrank_eq_zero] at hz
  rw [← hz, height_coordinate]

theorem unit_height_count (p s : ℕ) :
    ↑(p.choose s) ≤ {E : Submodule ℝ (Fin p → ℝ) |
      finrank ℝ E = s ∧ IsRational E ∧ height E ≤ 1}.encard := by
  simpa only [Fintype.card_fin] using choose_le_encard (ι := Fin p) s (le_refl (1 : ℝ))

end Optimlib.Examples.RationalSubspace

#print axioms Optimlib.RationalSubspace.integerLattice
#print axioms Optimlib.RationalSubspace.mem_integerLattice
#print axioms Optimlib.RationalSubspace.smul_mem_integerLattice_iff
#print axioms Optimlib.RationalSubspace.IsRational
#print axioms Optimlib.RationalSubspace.basisMatrix
#print axioms Optimlib.RationalSubspace.basisMatrix_mul_toMatrix
#print axioms Optimlib.RationalSubspace.gramDet
#print axioms Optimlib.RationalSubspace.gramDet_eq
#print axioms Optimlib.RationalSubspace.cast_gramDet
#print axioms Optimlib.RationalSubspace.basis_linearIndependent
#print axioms Optimlib.RationalSubspace.IsRational.span_basis
#print axioms Optimlib.RationalSubspace.isRational_of_span
#print axioms Optimlib.RationalSubspace.gramDet_pos
#print axioms Optimlib.RationalSubspace.height
#print axioms Optimlib.RationalSubspace.height_eq
#print axioms Optimlib.RationalSubspace.height_sq
#print axioms Optimlib.RationalSubspace.one_le_height
#print axioms Optimlib.RationalSubspace.IsRational.finrank_integerLattice
#print axioms Optimlib.RationalSubspace.isRational_iff
#print axioms Optimlib.RationalSubspace.coordinate
#print axioms Optimlib.RationalSubspace.mem_coordinate_integerLattice
#print axioms Optimlib.RationalSubspace.single_mem_coordinate
#print axioms Optimlib.RationalSubspace.coordinate_injective
#print axioms Optimlib.RationalSubspace.isRational_coordinate
#print axioms Optimlib.RationalSubspace.coordinateEquiv
#print axioms Optimlib.RationalSubspace.coordinateBasis
#print axioms Optimlib.RationalSubspace.coordinateBasis_apply
#print axioms Optimlib.RationalSubspace.height_coordinate
#print axioms Optimlib.RationalSubspace.finrank_coordinate
#print axioms Optimlib.RationalSubspace.choose_le_encard
#print axioms Optimlib.RationalSubspace.graph
#print axioms Optimlib.RationalSubspace.graphEquiv
#print axioms Optimlib.RationalSubspace.graphProjection
#print axioms Optimlib.RationalSubspace.mem_graphDomain
#print axioms Optimlib.RationalSubspace.graphLatticeEquiv
#print axioms Optimlib.RationalSubspace.finrank_graph
#print axioms Optimlib.RationalSubspace.graphDomain
#print axioms Optimlib.RationalSubspace.graph_basisMatrix
#print axioms Optimlib.RationalSubspace.finite_graphDomain_quotient
#print axioms Optimlib.RationalSubspace.height_graph
#print axioms Optimlib.RationalSubspace.det_add_vecMulVec
#print axioms Optimlib.RationalSubspace.IsIntegralRow
#print axioms Optimlib.RationalSubspace.isIntegralRow_graphDomain
#print axioms Optimlib.RationalSubspace.le_graphDomain_iff
#print axioms Optimlib.RationalSubspace.isIntegralRow_iff_basisMatrix
#print axioms Optimlib.RationalSubspace.exists_integralRow_cosets
#print axioms Optimlib.RationalSubspace.exists_graphDomain_row_cosets
#print axioms Optimlib.Examples.RationalSubspace.zero_height
#print axioms Optimlib.Examples.RationalSubspace.unit_height_count
