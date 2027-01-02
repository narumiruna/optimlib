module

public import Optimlib.Analysis.RationalSubspace
import Optimlib.Analysis.IntegerBasisExtension

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module Matrix

/-- Tang and Lim, arXiv:2612.27844, Lemma 12, p. 19. -/
theorem exists_integer_lift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {E : Submodule ℝ (ι → ℝ)} (b : Basis κ ℤ (integerLattice E)) (q : κ → ℤ) :
    ∃ z : ι → ℤ, ∀ i, (b i).val ⬝ᵥ z = q i := by
  classical
  obtain ⟨k, c, hc⟩ := exists_basis_extension le_top b
  have ht : integerLattice (⊤ : Submodule ℝ (ι → ℝ)) = ⊤ := rfl
  let d := c.map (LinearEquiv.ofTop _ ht)
  let f := d.constr ℤ (Sum.elim q 0)
  refine ⟨fun j => f (Pi.single j 1), fun i => ?_⟩
  have h : f (b i).val = q i := by
    rw [← hc i]
    exact d.constr_basis ℤ _ (Sum.inl i)
  simpa only [dotProduct, Pi.basisFun_repr, Pi.basisFun_apply, map_sum, map_smul, smul_eq_mul]
    using (congrArg f ((Pi.basisFun ℤ ι).sum_repr (b i).val)).trans h

end Optimlib.RationalSubspace
