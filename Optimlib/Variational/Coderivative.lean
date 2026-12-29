/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Variational.ConvexNormal

/-!
# Coderivatives and linear changes of coordinates

A coderivative pairs the input normal `u` with the negative output covector `-v`.
The product uses the sum inner product. Under a change of coordinates, points move by
the given equivalence and normals move by the adjoint of its inverse.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*}

/-- The graph of a set-valued map in input-first order. -/
def setValuedGraph (F : X → Set Y) : Set (WithLp 2 (X × Y)) :=
  {p | p.snd ∈ F p.fst}

@[simp] theorem mem_setValuedGraph {F : X → Set Y} {x : X} {y : Y} :
    WithLp.toLp 2 (x, y) ∈ setValuedGraph F ↔ y ∈ F x := Iff.rfl

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

section Coderivatives

variable {F : X → Set Y} {x u : X} {y v : Y}

/-- The regular coderivative uses Fréchet normals to the graph. -/
def regularCoderivative (F : X → Set Y) (x : X) (y v : Y) : Set X :=
  {u | WithLp.toLp 2 (u, -v) ∈ regularNormalConeAt (setValuedGraph F) (WithLp.toLp 2 (x, y))}

theorem mem_regularCoderivative_iff : u ∈ regularCoderivative F x y v ↔
    WithLp.toLp 2 (u, -v) ∈ regularNormalConeAt (setValuedGraph F) (WithLp.toLp 2 (x, y)) :=
  Iff.rfl

/-- The limiting coderivative uses Mordukhovich normals to the graph. -/
def limitingCoderivative (F : X → Set Y) (x : X) (y v : Y) : Set X :=
  {u | WithLp.toLp 2 (u, -v) ∈ limitingNormalConeAt (setValuedGraph F) (WithLp.toLp 2 (x, y))}

theorem mem_limitingCoderivative_iff : u ∈ limitingCoderivative F x y v ↔
    WithLp.toLp 2 (u, -v) ∈ limitingNormalConeAt (setValuedGraph F) (WithLp.toLp 2 (x, y)) :=
  Iff.rfl

private theorem convex_graph_continuousLinearMap (A : X →L[ℝ] Y) :
    Convex ℝ (setValuedGraph fun z => {A z}) := by
  intro p hp q hq a b _ _ _
  change p.snd = A p.fst at hp
  change q.snd = A q.fst at hq
  change a • p.snd + b • q.snd = A (a • p.fst + b • q.fst)
  rw [hp, hq, map_add, map_smul, map_smul]

section Hilbert

variable [CompleteSpace X] [CompleteSpace Y]

/-- On a linear graph the normal inequality tests `u - A.adjoint v` in every direction. -/
theorem regularCoderivative_continuousLinearMap (A : X →L[ℝ] Y) (x : X) (v : Y) :
    regularCoderivative (fun z => {A z}) x (A x) v = {A.adjoint v} := by
  ext u
  rw [mem_regularCoderivative_iff, mem_regularNormalConeAt_iff_of_convex
    (convex_graph_continuousLinearMap A), Set.mem_singleton_iff]
  have hpair (p : WithLp 2 (X × Y)) (hp : p.snd = A p.fst) :
      ⟪WithLp.toLp 2 (u, -v), p - WithLp.toLp 2 (x, A x)⟫ = ⟪u - A.adjoint v, p.fst - x⟫ := by
    rw [WithLp.prod_inner_apply]
    change ⟪u, p.fst - x⟫ + ⟪-v, p.snd - A x⟫ = _
    rw [hp, ← map_sub, inner_neg_left, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      ← sub_eq_add_neg]
  constructor
  · rintro ⟨_, h⟩
    let z := u - A.adjoint v + x
    have hz := h (WithLp.toLp 2 (z, A z)) rfl
    rw [hpair _ rfl, WithLp.toLp_fst] at hz
    simp only [z, add_sub_cancel_right] at hz
    exact sub_eq_zero.mp (real_inner_self_nonpos.mp hz)
  · intro hu
    refine ⟨rfl, fun p hp => ?_⟩
    rw [hpair p hp, hu, sub_self, inner_zero_left]

theorem limitingCoderivative_continuousLinearMap (A : X →L[ℝ] Y) (x : X) (v : Y) :
    limitingCoderivative (fun z => {A z}) x (A x) v = {A.adjoint v} := by
  rw [← regularCoderivative_continuousLinearMap A x v]
  ext u
  rw [mem_limitingCoderivative_iff, mem_regularCoderivative_iff,
    limitingNormalConeAt_eq_regularNormalConeAt (convex_graph_continuousLinearMap A)]

end Hilbert

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem regularCoderivative_linearMap (A : X →ₗ[ℝ] Y) (x : X) (v : Y) :
    regularCoderivative (fun z => {A z}) x (A x) v = {A.adjoint v} :=
  regularCoderivative_continuousLinearMap A.toContinuousLinearMap x v

theorem limitingCoderivative_linearMap (A : X →ₗ[ℝ] Y) (x : X) (v : Y) :
    limitingCoderivative (fun z => {A z}) x (A x) v = {A.adjoint v} :=
  limitingCoderivative_continuousLinearMap A.toContinuousLinearMap x v

end Coderivatives

section Coordinates

variable [CompleteSpace X] [CompleteSpace Y]
variable {S : Set X} {x u : X} {v : Y}

private theorem adjoint_symm_adjoint (e : X ≃L[ℝ] Y) (v : Y) :
    e.symm.toContinuousLinearMap.adjoint (e.toContinuousLinearMap.adjoint v) = v := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, e.apply_symm_apply]

private theorem push_regularNormal (e : X ≃L[ℝ] Y) (hu : u ∈ regularNormalConeAt S x) :
    e.symm.toContinuousLinearMap.adjoint u ∈ regularNormalConeAt (e '' S) (e x) := by
  refine ⟨Set.mem_image_of_mem e hu.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, hbound⟩ := e.symm.toContinuousLinearMap.bound
  have ht : Tendsto e.symm (𝓝[e '' S] (e x)) (𝓝[S] x) := by
    have h := e.symm.continuous.continuousWithinAt.tendsto_nhdsWithin
      (x := e x) (Set.mapsTo_image e.symm (e '' S))
    rwa [e.symm_image_image, e.symm_apply_apply] at h
  filter_upwards [ht.eventually (hu.2 (ε / C) (div_pos hε hC))] with y hy
  rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearEquiv.coe_coe, map_sub,
    e.symm_apply_apply]
  have hb := hbound (y - e x)
  rw [ContinuousLinearEquiv.coe_coe, map_sub, e.symm_apply_apply] at hb
  refine hy.trans ((mul_le_mul_of_nonneg_left hb (div_pos hε hC).le).trans ?_)
  rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']

private theorem push_limitingNormal (e : X ≃L[ℝ] Y) (hu : u ∈ limitingNormalConeAt S x) :
    e.symm.toContinuousLinearMap.adjoint u ∈ limitingNormalConeAt (e '' S) (e x) := by
  obtain ⟨hx, y, w, hy, hw, hreg⟩ := hu
  exact ⟨Set.mem_image_of_mem e hx, e ∘ y, e.symm.toContinuousLinearMap.adjoint ∘ w,
    (e.continuous.tendsto x).comp hy,
    (e.symm.toContinuousLinearMap.adjoint.continuous.tendsto u).comp hw,
    fun n => push_regularNormal e (hreg n)⟩

/-- To test a normal in the new coordinates, pull it back by the adjoint. -/
theorem mem_regularNormalConeAt_image_iff (e : X ≃L[ℝ] Y) :
    v ∈ regularNormalConeAt (e '' S) (e x) ↔ e.toContinuousLinearMap.adjoint v ∈
      regularNormalConeAt S x := by
  constructor
  · intro hv
    simpa only [e.symm_symm, e.symm_image_image, e.symm_apply_apply] using
      push_regularNormal e.symm hv
  · intro hv
    simpa only [adjoint_symm_adjoint] using push_regularNormal e hv

theorem mem_limitingNormalConeAt_image_iff (e : X ≃L[ℝ] Y) :
    v ∈ limitingNormalConeAt (e '' S) (e x) ↔ e.toContinuousLinearMap.adjoint v ∈
      limitingNormalConeAt S x := by
  constructor
  · intro hv
    simpa only [e.symm_symm, e.symm_image_image, e.symm_apply_apply] using
      push_limitingNormal e.symm hv
  · intro hv
    simpa only [adjoint_symm_adjoint] using push_limitingNormal e hv

/-- Regular normals transform by the inverse adjoint, without a convexity assumption. -/
theorem regularNormalConeAt_image (e : X ≃L[ℝ] Y) (S : Set X) (x : X) :
    regularNormalConeAt (e '' S) (e x) = e.symm.toContinuousLinearMap.adjoint ''
      regularNormalConeAt S x := by
  refine Set.Subset.antisymm (fun v hv => ?_) ?_
  · exact ⟨_, (mem_regularNormalConeAt_image_iff e).mp hv, adjoint_symm_adjoint e v⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact push_regularNormal e hu

theorem limitingNormalConeAt_image (e : X ≃L[ℝ] Y) (S : Set X) (x : X) :
    limitingNormalConeAt (e '' S) (e x) = e.symm.toContinuousLinearMap.adjoint ''
      limitingNormalConeAt S x := by
  refine Set.Subset.antisymm (fun v hv => ?_) ?_
  · exact ⟨_, (mem_limitingNormalConeAt_image_iff e).mp hv, adjoint_symm_adjoint e v⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact push_limitingNormal e hu

end Coordinates

end Optimlib
