/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Conjugate
public import Optimlib.Optimality.NormalMultiplier
public import Optimlib.Variational.PreimageBound
public import Optimlib.Variational.PreimageTangent
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

def preimageCriticalCone (f : X → ℝ) (F : X → Y) (S : Set Y) (x : X) : Set X :=
  {d | fderiv ℝ f x d ≤ 0 ∧ fderiv ℝ F x d ∈ posTangentConeAt S (F x)}

noncomputable def preimageLagrangian (f : X → ℝ) (F : X → Y) (w : Y) (z : X) : ℝ :=
  f z + ⟪w, F z⟫

variable {f : X → ℝ} {F : X → Y} {S : Set Y} {x : X}

theorem directionalSecond_preimageLagrangian (hf : ContDiffAt ℝ 2 f x)
    (hF : ContDiffAt ℝ 2 F x) (w : Y) (d : X) :
    directionalSecond (preimageLagrangian f F w) x d =
      directionalSecond f x d + ⟪w, directionalSecond F x d⟫ := by
  let B := ContinuousLinearMap.compL ℝ X Y ℝ (innerSL ℝ w)
  have he : fderiv ℝ (preimageLagrangian f F w) =ᶠ[𝓝 x] fderiv ℝ f + B ∘ fderiv ℝ F := by
    filter_upwards [hf.eventually (by simp), hF.eventually (by simp)] with z hz hZ
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.add
      ((innerSL ℝ w).hasFDerivAt.comp z (hZ.differentiableAt (by simp)).hasFDerivAt)).fderiv
  have hf' := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hF' := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [directionalSecond_apply, he.fderiv_eq,
    (hf'.hasFDerivAt.add (B.hasFDerivAt.comp x hF'.hasFDerivAt)).fderiv]
  rfl

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem secondOrder_preimage (hS : IsClosed S) (hx : F x ∈ S) (hf : ContDiffAt ℝ 2 f x)
    (hF : ContDiffAt ℝ 2 F x) (hmin : IsLocalMinOn f (F ⁻¹' S) x)
    (L : Submodule ℝ Y) (hL : (L : Set Y) = clarkeTangentConeAt S (F x))
    (hnd : ∀ z : Y, ∃ d : X, ∃ l ∈ L, z = fderiv ℝ F x d + l)
    (hadd : ∀ d ∈ posTangentConeAt S (F x), ∀ a ∈ secondOrderTangentSet S (F x) d,
      ∀ l ∈ L, a + l ∈ secondOrderTangentSet S (F x) d) :
    ∃ w : Y, normalMultiplierSet f (fderiv ℝ F x) x (regularNormalConeAt S (F x)) = {w} ∧
      normalMultiplierSet f (fderiv ℝ F x) x (limitingNormalConeAt S (F x)) = {w} ∧
      normalMultiplierSet f (fderiv ℝ F x) x (clarkeNormalConeAt S (F x)) = {w} ∧
      ∀ d ∈ preimageCriticalCone f F S x,
        supportFunction (secondOrderTangentSet S (F x) (fderiv ℝ F x d)) w ≤
          (directionalSecond (preimageLagrangian f F w) x d : EReal) := by
  have hF₁ : ContDiffAt ℝ 1 F x := hF.of_le (by norm_num)
  have hb := exists_preimage_error_bound hS hx hF₁ (by rw [← hL]; exact hnd)
  have hlift (d : X) (hd : fderiv ℝ F x d ∈ posTangentConeAt S (F x)) :=
    mem_posTangentConeAt_preimage_of_bound hx hF₁ hb hd
  have hf₁ := hf.differentiableAt (by simp)
  obtain ⟨w, hr, hl, hc⟩ := exists_unique_normalMultiplier hx hf₁ hmin (fderiv ℝ F x) L hL hnd hlift
  refine ⟨w, hr, hl, hc, fun d hd => ?_⟩
  obtain ⟨hw, hstat⟩ := (Set.eq_singleton_iff_unique_mem.mp hc).1
  have hd₀ := fderiv_eq_zero_of_lifted_tangent hf₁ hmin (fderiv ℝ F x) hlift hd.2 hd.1
  rw [directionalSecond_preimageLagrangian hf hF, supportFunction]
  refine iSup_le fun a => iSup_le fun ha => EReal.coe_le_coe ?_
  obtain ⟨p, l, hLmem, hp⟩ := hnd (a - directionalSecond F x d)
  have he : a = fderiv ℝ F x p + directionalSecond F x d + l := by
    rw [eq_add_of_sub_eq hp, add_right_comm]
  have hacc : p ∈ secondOrderTangentSet (F ⁻¹' S) x d := by
    apply mem_secondOrderTangentSet_preimage_of_bound hx hF hb
    simpa only [he, add_neg_cancel_right] using hadd _ hd.2 a ha (-l) (L.neg_mem hLmem)
  have hzero : ⟪w, l⟫ = 0 := by
    refine le_antisymm (hw.2 l (hL.subset hLmem)) ?_
    simpa only [inner_neg_right, neg_nonpos] using hw.2 (-l) (hL.subset (L.neg_mem hLmem))
  rw [he, inner_add_right, hzero, add_zero, inner_add_right]
  linarith [hstat p, isLocalMinOn_secondOrder_nonneg hmin hf hd₀ hacc]

end Optimlib
