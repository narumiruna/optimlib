/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Nguyen, Alcantara, Hao and Chen (2025, p. 44), Definition 3.1.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

local notation "X" => PiLp 2 H

def UniformBlockP (F : X → X) (ρ ξ : ℝ) : Prop :=
  ∀ x y, ∃ i, ρ * ‖x - y‖ ^ ξ ≤ ⟪x i - y i, F x i - F y i⟫

def UniformFixedBlockP (F : X → X) (ρ ξ : ℝ) : Prop :=
  ∃ i, ∀ x y, ρ * ‖x - y‖ ^ ξ ≤ ⟪x i - y i, F x i - F y i⟫

variable {ρ ξ : ℝ}

theorem UniformFixedBlockP.uniformBlockP {F : X → X} (h : UniformFixedBlockP F ρ ξ) :
    UniformBlockP F ρ ξ := by
  obtain ⟨i, hi⟩ := h
  exact fun x y => ⟨i, hi x y⟩

theorem not_uniformFixedBlockP [Nontrivial ι] [∀ i, Nontrivial (H i)] (F : X → X)
    (hρ : 0 < ρ) (_hξ : 1 < ξ) : ¬ UniformFixedBlockP F ρ ξ := by
  classical
  rintro ⟨i, hi⟩
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨u, hu⟩ := exists_ne (0 : H j)
  specialize hi (PiLp.single 2 j u) 0
  rw [sub_zero, PiLp.norm_single, PiLp.single_eq_of_ne _ hji.symm, PiLp.zero_apply,
    sub_zero, inner_zero_left] at hi
  exact (mul_pos hρ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hu) ξ)).not_ge hi

theorem uniformBlockP_id [Nonempty ι] :
    UniformBlockP (id : X → X) (Fintype.card ι : ℝ)⁻¹ 2 := by
  intro x y
  simp only [id_eq, Real.rpow_two, real_inner_self_eq_norm_sq]
  have hc : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have h : ∑ _i : ι, (Fintype.card ι : ℝ)⁻¹ * ‖x - y‖ ^ 2 ≤ ∑ i, ‖x i - y i‖ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel_left₀ hc.ne',
      PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, le_refl]
  simpa only [Finset.mem_univ, true_and] using Finset.exists_le_of_sum_le Finset.univ_nonempty h

theorem uniformFixedBlockP_id [Unique ι] : UniformFixedBlockP (id : X → X) 1 2 := by
  refine ⟨default, fun x y => ?_⟩
  rw [one_mul, Real.rpow_two, PiLp.norm_sq_eq_of_L2, Fintype.sum_unique, PiLp.sub_apply,
    id_eq, id_eq, real_inner_self_eq_norm_sq]

end Optimlib
