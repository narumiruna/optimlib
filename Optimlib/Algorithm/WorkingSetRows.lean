/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite row operators

Express directional constraints as one map into a Euclidean multiplier space.
Its adjoint converts the multipliers back to a sum of row vectors.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The continuous linear map with the given rows, including the empty family. -/
noncomputable def rowMap (a : ι → E) : E →L[ℝ] EuclideanSpace ℝ ι :=
  (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (a i))

/-- Each coordinate is the inner product with its row. -/
@[simp] theorem rowMap_apply (a : ι → E) (x : E) (i : ι) : rowMap a x i = ⟪a i, x⟫ := rfl

variable [Fintype ι] [CompleteSpace E]

/-- The adjoint is the row combination used in stationarity equations. -/
theorem adjoint_rowMap_apply (a : ι → E) (μ : EuclideanSpace ℝ ι) :
    (rowMap a).adjoint μ = ∑ i, μ i • a i := by
  apply ext_inner_right ℝ
  intro x
  simp only [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply, rowMap_apply,
    Real.inner_apply, sum_inner, real_inner_smul_left]

/-- Independent rows allow arbitrary right-hand sides and conversely. -/
theorem surjective_rowMap_iff {a : ι → E} :
    Function.Surjective (rowMap a) ↔ LinearIndependent ℝ a := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hs m hm i
    let μ : EuclideanSpace ℝ ι := WithLp.toLp 2 m
    have hz : (rowMap a).adjoint μ = 0 := (adjoint_rowMap_apply a μ).trans hm
    have he : μ = 0 := by
      apply ext_inner_right ℝ
      intro y
      obtain ⟨x, rfl⟩ := hs y
      rw [← ContinuousLinearMap.adjoint_inner_left, hz, inner_zero_left, inner_zero_left]
    exact congrArg (fun y : EuclideanSpace ℝ ι => y i) he
  · intro h y
    have hi : Function.Injective (rowMap a).adjoint := by
      rw [injective_iff_map_eq_zero]
      intro μ hμ
      rw [adjoint_rowMap_apply] at hμ
      exact PiLp.ext (h μ.ofLp hμ)
    have hs : Function.Surjective ((rowMap a).comp (rowMap a).adjoint).toLinearMap :=
      LinearMap.injective_iff_surjective.mp ((rowMap a).self_comp_adjoint_injective_iff.mpr hi)
    obtain ⟨μ, hμ⟩ := hs y
    exact ⟨(rowMap a).adjoint μ, hμ⟩

end Optimlib
