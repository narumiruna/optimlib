/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Cone.Projection

public section

namespace Optimlib

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

section
variable [∀ i, NormedSpace ℝ (E i)] (K : ∀ i, ProperCone ℝ (E i))

/-- The product of closed convex cones in `PiLp 2 E`. For a finite index type,
`PiLp.inner_apply` gives the inner product as a sum of block inner products. -/
def productCone : ProperCone ℝ (PiLp 2 E) :=
  ⨅ i, (K i).comap (PiLp.proj 2 E i)

/-- Membership in the product is equivalent to membership in every block. -/
@[simp] theorem mem_productCone (x : PiLp 2 E) :
    x ∈ productCone K ↔ ∀ i, x i ∈ K i :=
  ClosedSubmodule.mem_iInf

end

variable [Fintype ι] [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
variable (K : ∀ i, ProperCone ℝ (E i))

/-- The positive dual of a finite product is the product of the positive duals. -/
theorem innerDual_productCone :
    ProperCone.innerDual (productCone K : Set (PiLp 2 E)) =
      productCone (fun i => ProperCone.innerDual (K i : Set (E i))) := by
  classical
  ext y
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_productCone, PiLp.inner_apply]
  constructor
  · intro hy i x hx
    have hs : ∀ j, PiLp.single (β := E) 2 i x j ∈ K j := by
      intro j
      by_cases h : j = i
      · subst j
        simpa using hx
      · rw [PiLp.single_eq_of_ne _ h]
        exact (K j).zero_mem
    specialize hy hs
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), PiLp.single_eq_same] at hy
    · exact hy
    · intro j _ hji
      rw [PiLp.single_eq_of_ne _ hji, inner_zero_left]
  · intro hy x hx
    exact Finset.sum_nonneg fun i _ => hy i (hx i)

/-- Metric projection onto a product of cones projects each block separately. -/
theorem coneProjection_productCone (z : PiLp 2 E) :
    coneProjection (productCone K) z = WithLp.toLp 2 (fun i => coneProjection (K i) (z i)) := by
  have h i := (coneProjection_eq_iff_inner_le_zero (K i) (z i) _).mp rfl
  rw [coneProjection_eq_iff_inner_le_zero, mem_productCone]
  refine ⟨fun i => (h i).1, ?_⟩
  intro w hw
  rw [PiLp.inner_apply]
  exact Finset.sum_nonpos fun i _ => (h i).2 _ ((mem_productCone K w).mp hw i)

/-- Each coordinate of the projection is the projection onto the corresponding cone. -/
@[simp] theorem coneProjection_productCone_apply (z : PiLp 2 E) (i : ι) :
    coneProjection (productCone K) z i = coneProjection (K i) (z i) := by
  rw [coneProjection_productCone]

end Optimlib
