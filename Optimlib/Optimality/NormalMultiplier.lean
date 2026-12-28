/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.TangentAddition
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Normal multipliers for inverse-image constraints

For a local minimum subject to `F x ∈ S`, lifting tangent directions gives a first-order
inequality. If the range of the linearization and the Clarke tangent subspace sum to the
whole target, this inequality gives one common regular, limiting and Clarke multiplier.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {f : X → ℝ} {F : X → Y} {S : Set Y} {x : X}

/-- Multipliers in `N` satisfying stationarity for the objective `f` and linearization `A`. -/
def normalMultiplierSet (f : X → ℝ) (A : X →L[ℝ] Y) (x : X) (N : Set Y) : Set Y :=
  {w | w ∈ N ∧ ∀ d : X, fderiv ℝ f x d + ⟪w, A d⟫ = 0}

/-- A linearized tangent direction with nonpositive objective derivative has zero
objective derivative at a local minimum, provided such directions lift. -/
theorem fderiv_eq_zero_of_lifted_tangent (hf : DifferentiableAt ℝ f x)
    (hmin : IsLocalMinOn f (F ⁻¹' S) x) (A : X →L[ℝ] Y)
    (hlift : ∀ d, A d ∈ posTangentConeAt S (F x) → d ∈ posTangentConeAt (F ⁻¹' S) x)
    {d : X} (hd : A d ∈ posTangentConeAt S (F x)) (hle : fderiv ℝ f x d ≤ 0) :
    fderiv ℝ f x d = 0 :=
  le_antisymm hle (hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt (hlift d hd))

variable [FiniteDimensional ℝ Y]

/-- Factor `-g` through `(d, l) ↦ A d + l` and represent the resulting functional by a vector. -/
private theorem exists_inner_factor (A : X →L[ℝ] Y) (L : Submodule ℝ Y)
    (hnd : ∀ z : Y, ∃ d : X, ∃ l ∈ L, z = A d + l) (g : X →L[ℝ] ℝ)
    (hvanish : ∀ d, A d ∈ L → g d = 0) :
    ∃ w : Y, ∀ d : X, ∀ l ∈ L, ⟪w, A d + l⟫ = -g d := by
  let B := A.toLinearMap.coprod L.subtype
  let G := (-g.toLinearMap).comp (LinearMap.fst ℝ X L)
  have hB : Function.Surjective B := by
    intro z
    obtain ⟨d, l, hl, hz⟩ := hnd z
    exact ⟨(d, ⟨l, hl⟩), hz.symm⟩
  have hker : B.ker ≤ G.ker := by
    rintro ⟨d, l⟩ h
    change A d + (l : Y) = 0 at h
    change -g d = 0
    rw [hvanish d (by rw [eq_neg_of_add_eq_zero_left h]; exact L.neg_mem l.property), neg_zero]
  let q : Y →ₗ[ℝ] ℝ := LinearMap.liftOfSurjective hB ⟨G, hker⟩
  refine ⟨(InnerProductSpace.toDual ℝ Y).symm q.toContinuousLinearMap, fun d l hl => ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.equivOfSurjective_apply hB hker (m := (d, ⟨l, hl⟩))

/-- If linearized tangents lift and the range of `A` spans the target together with the
Clarke tangent subspace, all three normal multiplier sets are the same singleton. -/
theorem exists_unique_normalMultiplier (hx : F x ∈ S) (hf : DifferentiableAt ℝ f x)
    (hmin : IsLocalMinOn f (F ⁻¹' S) x) (A : X →L[ℝ] Y) (L : Submodule ℝ Y)
    (hL : (L : Set Y) = clarkeTangentConeAt S (F x))
    (hnd : ∀ z : Y, ∃ d : X, ∃ l ∈ L, z = A d + l)
    (hlift : ∀ d, A d ∈ posTangentConeAt S (F x) → d ∈ posTangentConeAt (F ⁻¹' S) x) :
    ∃ w : Y, normalMultiplierSet f A x (regularNormalConeAt S (F x)) = {w} ∧
      normalMultiplierSet f A x (limitingNormalConeAt S (F x)) = {w} ∧
      normalMultiplierSet f A x (clarkeNormalConeAt S (F x)) = {w} := by
  have hcl : (L : Set Y) ⊆ clarkeTangentConeAt S (F x) := hL.subset
  have ht := hcl.trans (clarkeTangentConeAt_subset_posTangentConeAt S (F x))
  have hdir (d : X) (hd : A d ∈ posTangentConeAt S (F x)) : 0 ≤ fderiv ℝ f x d :=
    hmin.hasFDerivWithinAt_nonneg hf.hasFDerivAt.hasFDerivWithinAt (hlift d hd)
  have hvanish (d : X) (hd : A d ∈ L) : fderiv ℝ f x d = 0 := by
    apply fderiv_eq_zero_of_lifted_tangent hf hmin A hlift (ht hd)
    simpa only [map_neg, neg_nonneg] using hdir (-d) (by rw [map_neg]; exact ht (L.neg_mem hd))
  obtain ⟨w, hw⟩ := exists_inner_factor A L hnd (fderiv ℝ f x) hvanish
  have hreg : w ∈ regularNormalConeAt S (F x) := by
    rw [regularNormalConeAt_eq_conePolar hx, SetLike.mem_coe, mem_conePolar]
    intro z hz
    obtain ⟨d, l, hl, rfl⟩ := hnd z
    rw [hw d l hl, neg_nonpos]
    apply hdir
    simpa only [add_neg_cancel_right] using
      add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt hz (hcl (L.neg_mem hl))
  have hstat (d : X) : fderiv ℝ f x d + ⟪w, A d⟫ = 0 := by
    simpa only [add_zero, neg_eq_iff_add_eq_zero] using (hw d 0 L.zero_mem).symm
  have huniq (v : Y) (hv : v ∈ clarkeNormalConeAt S (F x))
      (hs : ∀ d, fderiv ℝ f x d + ⟪v, A d⟫ = 0) : v = w := by
    apply ext_inner_right ℝ
    intro z
    obtain ⟨d, l, hl, rfl⟩ := hnd z
    have hzero : ⟪v, l⟫ = 0 := by
      refine le_antisymm (hv.2 l (hcl hl)) ?_
      simpa only [inner_neg_right, neg_nonpos] using hv.2 (-l) (hcl (L.neg_mem hl))
    rw [hw d l hl, inner_add_right, hzero, add_zero, eq_neg_of_add_eq_zero_right (hs d)]
  have hrl := regularNormalConeAt_subset_limitingNormalConeAt S (F x)
  have hlc := limitingNormalConeAt_subset_clarkeNormalConeAt S (F x)
  refine ⟨w, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hreg, hstat⟩, ?_⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hrl hreg, hstat⟩, ?_⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hlc (hrl hreg), hstat⟩, ?_⟩⟩
  · exact fun v hv => huniq v (hlc (hrl hv.1)) hv.2
  · exact fun v hv => huniq v (hlc hv.1) hv.2
  · exact fun v hv => huniq v hv.1 hv.2

end Optimlib
