module

public import Optimlib.Analysis.RationalSubspace

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

theorem exists_basis_extension {ι α : Type*} [Fintype ι] [Fintype α]
    {U V : Submodule ℝ (ι → ℝ)} (hUV : U ≤ V) (b : Basis α ℤ (integerLattice U)) :
    ∃ (k : ℕ) (c : Basis (α ⊕ Fin k) ℤ (integerLattice V)),
      ∀ i, (c (Sum.inl i)).val = (b i).val := by
  have h : integerLattice U ≤ integerLattice V :=
    fun _ hx => mem_integerLattice.mpr (hUV (mem_integerLattice.mp hx))
  let L := (integerLattice U).submoduleOf (integerLattice V)
  have : IsTorsionFree ℤ (integerLattice V ⧸ L) := by
    apply IsTorsionFree.of_smul_eq_zero
    intro a x
    refine Submodule.Quotient.induction_on L x fun z => ?_
    simp only [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    intro hz
    exact or_iff_not_imp_left.mpr fun ha => (smul_mem_integerLattice_iff ha).mp hz
  have hex : Function.Exact (Submodule.inclusion h) L.mkQ :=
    LinearMap.exact_iff.mpr (L.ker_mkQ.trans (Submodule.range_inclusion _ _ h).symm)
  obtain ⟨s, hs⟩ := L.mkQ.exists_rightInverse_of_surjective L.range_mkQ
  obtain ⟨e, he, -⟩ := hex.splitSurjectiveEquiv (Submodule.inclusion_injective h) ⟨s, hs⟩
  refine ⟨_, (b.prod (finBasis ℤ (integerLattice V ⧸ L))).map e.symm, fun i => ?_⟩
  rw [Basis.map_apply, Basis.prod_apply, Sum.elim_inl, Function.comp_apply]
  exact congrArg Subtype.val (LinearMap.congr_fun he (b i)).symm

end Optimlib.RationalSubspace
