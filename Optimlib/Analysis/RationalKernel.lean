module

public import Optimlib.Analysis.RationalSubspace
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Module

theorem IsRational.inf_ker {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)}
    {f : (ι → ℝ) →ₗ[ℝ] ℝ} (hE : IsRational E)
    (hi : ∀ z : ι → ℤ, integerPoint z ∈ E → ∃ j : ℤ, f (integerPoint z) = (j : ℝ))
    (hne : ∃ x ∈ E, f x ≠ 0) :
    IsRational (E ⊓ LinearMap.ker f) ∧ finrank ℝ ↥(E ⊓ LinearMap.ker f) + 1 = finrank ℝ E := by
  obtain ⟨x, hx, hfx⟩ := hne
  constructor
  · unfold IsRational at hE ⊢
    have hnot : ¬E ≤ LinearMap.ker f := fun h => hfx (h hx)
    rw [← hE, Submodule.span_le] at hnot
    obtain ⟨_, ⟨z, hz, rfl⟩, hfz⟩ := Set.not_subset.mp hnot
    change f (integerPoint z) ≠ 0 at hfz
    obtain ⟨j, hj⟩ := hi z (mem_integerLattice.mp hz)
    let P : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      f (integerPoint z) • LinearMap.id - f.smulRight (integerPoint z)
    have hP (y : ι → ℝ) : P y = f (integerPoint z) • y - f y • integerPoint z := rfl
    refine le_antisymm (Submodule.span_le.mpr ?_) (le_trans (b := E.map P) ?_ ?_)
    · rintro _ ⟨w, hw, rfl⟩
      exact mem_integerLattice.mp hw
    · rintro y ⟨hy, hfy⟩
      apply ((E.map P).smul_mem_iff hfz).mp
      exact ⟨y, hy, by rw [hP, LinearMap.mem_ker.mp hfy, zero_smul, sub_zero]⟩
    · conv_lhs => rw [← hE, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := hi y (mem_integerLattice.mp hy)
      have he : integerPoint (j • y - k • z) = P (integerPoint y) := by
        rw [hP, hj, hk]
        ext i
        simp [integerPoint]
      refine ⟨_, mem_integerLattice.mpr ?_, he⟩
      rw [he, hP]
      refine ⟨E.sub_mem (E.smul_mem _ (mem_integerLattice.mp hy))
        (E.smul_mem _ (mem_integerLattice.mp hz)), LinearMap.mem_ker.mpr ?_⟩
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]
  · have hn : f.domRestrict E ≠ 0 := fun h => hfx (LinearMap.congr_fun h ⟨x, hx⟩)
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq,
      ← LinearMap.ker_domRestrict]
    exact Dual.finrank_ker_add_one_of_ne_zero hn

end Optimlib.RationalSubspace
