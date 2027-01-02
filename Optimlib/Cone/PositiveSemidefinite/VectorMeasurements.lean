module

public import Optimlib.Cone.PositiveSemidefinite.AuxiliaryShift

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Module
open scoped RealInnerProductSpace

theorem exists_contractive_leftInverse {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (f : U →L[ℝ] V) (hf : ∀ x, ‖x‖ ≤ ‖f x‖) :
    ∃ g : V →L[ℝ] U, ‖g‖ ≤ 1 ∧ Function.LeftInverse g f := by
  have hk : LinearMap.ker f.toLinearMap = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun x hx => norm_le_zero_iff.mp ((hf x).trans ?_)
    change f x = 0 at hx
    rw [hx, norm_zero]
  obtain ⟨g, hg⟩ := f.toLinearMap.exists_leftInverse_of_injective hk
  have ht (x) : g (f x) = x := DFunLike.congr_fun hg x
  let K := LinearMap.range f.toLinearMap
  refine ⟨(LinearMap.toContinuousLinearMap g).comp K.starProjection, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    refine le_trans ?_ (K.norm_starProjection_apply_le x)
    have hm : K.starProjection x ∈ K := (K.orthogonalProjectionOnto x).property
    change ‖g (K.starProjection x)‖ ≤ _
    obtain ⟨u, hu⟩ := hm
    change f u = _ at hu
    rw [← hu, ht]
    exact hf _
  intro x
  change g (K.starProjection (f x)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr (show f x ∈ K from ⟨x, rfl⟩), ht]

namespace AuxiliaryGrid

open TranslationCount

variable {m n r H : ℕ} {W : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "U" => EuclideanSpace ℝ (Fin r)

noncomputable def measurements (p : SymmetricGrid n r H) : S →L[ℝ] U :=
  rowMap fun k => matrix (fun j => (p k j).val)

theorem vector_measurements (a : Fin m → S) (v : Shift n m) (b : Fin r → Fin m → ℤ)
    (p : SymmetricGrid n r H) (Y : S) :
    rowMap (rows a (v + vectorShift b p)) Y = rowMap (rows a v) Y +
      (rowMap (column ∘ b)).adjoint (measurements p Y) := by
  rw [adjoint_rowMap_apply]
  ext i
  simp [measurements, rows_vectorShift, inner_add_left, sum_inner, real_inner_smul_left,
    column, integerPoint, mul_comm]

/-- Tang and Lim, arXiv:2612.27844, §5.3, (65). -/
theorem IsComplement.vector_test {E : Submodule ℝ (Fin m → ℝ)} {b : Fin r → Fin m → ℤ}
    (h : IsComplement W E b) :
    ∃ g : V →L[ℝ] U, ‖g‖ ≤ 1 ∧ Function.LeftInverse g (rowMap (column ∘ b)).adjoint ∧
      ∀ {n H : ℕ} (a : Fin m → SymmetricMatrix (Fin n)) (v : Shift n m) (p : SymmetricGrid n r H)
        (Y : SymmetricMatrix (Fin n)) (t : V),
        ‖measurements p Y - g (t - rowMap (rows a v) Y)‖ ≤
          ‖rowMap (rows a (v + vectorShift b p)) Y - t‖ := by
  have hl (x : U) : ‖x‖ ≤ ‖(rowMap (column ∘ b)).adjoint x‖ := by
    rw [adjoint_rowMap_apply]
    exact h.lower x
  obtain ⟨g, hg, hi⟩ := exists_contractive_leftInverse _ hl
  refine ⟨g, hg, hi, ?_⟩
  intro n H a v p Y t
  have h₁ : ∀ z, ‖g z‖ ≤ ‖z‖ := fun z => (g.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) hg)
  refine le_trans ?_ (h₁ _)
  rw [vector_measurements, map_sub, map_sub, map_add, hi _]
  exact le_of_eq (congrArg norm (by abel))

end AuxiliaryGrid
end Optimlib
