module

public import Optimlib.Analysis.PenalizedMinimizer
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open PenalizedMinimizer
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

def residual (E : Submodule ℝ (ι → ℝ)) (x : X) : X :=
  (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ.starProjection x

theorem norm_residual (E : Submodule ℝ (ι → ℝ)) (x : X) : ‖residual E x‖ = distance x E := by
  rw [residual, Submodule.norm_starProjection_eq_infDist, Submodule.orthogonal_orthogonal]
  rfl

theorem sub_residual_mem (E : Submodule ℝ (ι → ℝ)) (x : X) : (x - residual E x).ofLp ∈ E := by
  let V := E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap
  obtain ⟨z, hz, he⟩ := V.starProjection_apply_mem x
  rw [residual, Submodule.starProjection_orthogonal_val, sub_sub_cancel, ← he]
  exact hz

/-- Tang and Lim, arXiv:2612.27844, Lemma 6, (21). -/
def annihilator (E : Submodule ℝ (ι → ℝ)) (F : Submodule ℝ (κ → ℝ)) :
    AddSubgroup (Y →L[ℝ] X) where
  carrier := {A | (∀ x : X, x.ofLp ∈ E → A.adjoint x = 0) ∧ (∀ y : Y, y.ofLp ∈ F → A y = 0)}
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ => rfl⟩
  add_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    exact ⟨fun x hx => by simp [hA x hx, hB x hx], fun y hy => by simp [hA' y hy, hB' y hy]⟩
  neg_mem' := by
    rintro A ⟨hx, hy⟩
    exact ⟨fun x h => by simp [hx x h], fun y h => by simp [hy y h]⟩

variable {E E' : Submodule ℝ (ι → ℝ)} {F F' : Submodule ℝ (κ → ℝ)}
  {A : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι}

theorem annihilator_anti (he : E ≤ E') (hf : F ≤ F') : annihilator E' F' ≤ annihilator E F :=
  fun _ h => ⟨fun x hx => h.1 x (he hx), fun y hy => h.2 y (hf hy)⟩

/-- Tang and Lim, arXiv:2612.27844, Lemma 6, (22). -/
theorem inner_residual (h : A ∈ annihilator E F) (x : X) (y : Y) :
    ⟪residual E x, A (residual F y)⟫ = ⟪x, A y⟫ := by
  have hx := h.1 _ (sub_residual_mem E x)
  have hy := h.2 _ (sub_residual_mem F y)
  rw [map_sub, sub_eq_zero] at hx hy
  rw [← hy, ← ContinuousLinearMap.adjoint_inner_left, ← hx,
    ContinuousLinearMap.adjoint_inner_left]

theorem abs_inner_le_distance (h : A ∈ annihilator E F) (x : X) (y : Y) :
    |⟪x, A y⟫| ≤ ‖A‖ * distance x E * distance y F := by
  rw [← inner_residual h, ← norm_residual, ← norm_residual, mul_comm ‖A‖, mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))

def normal (E : Submodule ℝ (ι → ℝ)) (e x : X) : X := ⟪e, x⟫⁻¹ • residual E x

theorem normal_bounds {e x : EuclideanSpace ℝ ι} (hp : 0 < distance x E)
    (he : distance x E ≤ ⟪e, x⟫) (ho : ∀ z : X, z.ofLp ∈ E → ⟪e, z⟫ = 0) :
    ⟪e, normal E e x⟫ = 1 ∧ ‖normal E e x‖ ≤ 1 := by
  have h := hp.trans_le he
  have hx := ho _ (sub_residual_mem E x)
  rw [inner_sub_right, sub_eq_zero] at hx
  rw [normal, real_inner_smul_right, ← hx, inv_mul_cancel₀ h.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h), norm_residual, inv_mul_le_iff₀ h, mul_one]
  exact ⟨rfl, he⟩

/-- Tang and Lim, arXiv:2612.27844, (24), (37). -/
theorem inner_normal (h : A ∈ annihilator E F) (e x : X) (f y : Y) :
    ⟪normal E e x, A (normal F f y)⟫ = ⟪x, A y⟫ / (⟪e, x⟫ * ⟪f, y⟫) := by
  rw [normal, normal, map_smul, real_inner_smul_left, real_inner_smul_right, inner_residual h,
    div_eq_mul_inv, mul_inv]
  ring

end Optimlib.TranslationCount
