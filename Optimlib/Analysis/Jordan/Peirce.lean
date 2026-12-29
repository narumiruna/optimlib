/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Operators
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Peirce decomposition at one idempotent

The three polynomial projections are defined without choosing an eigenbasis.
The argument applies to a real inner product space of arbitrary dimension.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

variable {c x y : E} {a b : ℝ}

/-- The Peirce space for weight `a` at `c`. -/
noncomputable def peirce (c : E) (a : ℝ) : Submodule ℝ E :=
  Module.End.eigenspace (h.leftMul c) a

theorem mem_peirce : x ∈ h.peirce c a ↔ prod c x = a • x :=
  Module.End.mem_eigenspace_iff

theorem mem_peirce_zero : x ∈ h.peirce c 0 ↔ prod c x = 0 := by
  rw [h.mem_peirce, zero_smul]

theorem mem_peirce_one : x ∈ h.peirce c 1 ↔ prod c x = x := by
  rw [h.mem_peirce, one_smul]

theorem peirce_orthogonal (hab : a ≠ b) (hx : x ∈ h.peirce c a)
    (hy : y ∈ h.peirce c b) : ⟪x, y⟫ = 0 := by
  have he := h.leftMul_isSymmetric c x y
  rw [leftMul_apply, leftMul_apply, h.mem_peirce.mp hx, h.mem_peirce.mp hy,
    real_inner_smul_left, real_inner_smul_right] at he
  exact (mul_eq_zero.mp (show (a - b) * ⟪x, y⟫ = 0 by rw [sub_mul, he, sub_self])).resolve_left
    (sub_ne_zero.mpr hab)

/-- Linearizing once at the idempotent leaves an operator commuting with multiplication
by that idempotent. -/
theorem peirce_commute (hc : prod c c = c) (x : E) :
    Commute (h.leftMul c) (h.leftMul ((2 : ℝ) • prod c x - x)) := by
  have hp := h.cyclic_commutator c c x
  rw [hc, h.comm x c] at hp
  simp only [Ring.lie_def] at hp
  change h.leftMul c * _ = _ * h.leftMul c
  rw [map_sub, map_smul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
  linear_combination (norm := module) hp

theorem peirce_cubic_apply (hc : prod c c = c) (x : E) :
    let L := h.leftMul c
    (2 : ℝ) • L (L (L x)) - (3 : ℝ) • L (L x) + L x = 0 := by
  let L := h.leftMul c
  let z := (2 : ℝ) • L x - x
  have he : L (prod z c) = prod z (prod c c) :=
    LinearMap.congr_fun (h.peirce_commute hc x).eq c
  rw [hc, h.comm z c] at he
  change L (L ((2 : ℝ) • L x - x)) = L ((2 : ℝ) • L x - x) at he
  simp only [map_sub, map_smul] at he
  linear_combination (norm := module) he

theorem peirce_cubic (hc : prod c c = c) :
    let L := h.leftMul c
    L * ((2 : ℝ) • L - 1) * (L - 1) = 0 := by
  intro L
  ext x
  simp only [mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_smul, map_sub, LinearMap.zero_apply]
  linear_combination (norm := module) h.peirce_cubic_apply hc x

noncomputable def peirceOne (c : E) : Module.End ℝ E :=
  (2 : ℝ) • (h.leftMul c * h.leftMul c) - h.leftMul c

noncomputable def peirceHalf (c : E) : Module.End ℝ E :=
  (4 : ℝ) • (h.leftMul c - h.leftMul c * h.leftMul c)

noncomputable def peirceZero (c : E) : Module.End ℝ E :=
  1 - (3 : ℝ) • h.leftMul c + (2 : ℝ) • (h.leftMul c * h.leftMul c)

theorem peirceOne_mem (hc : prod c c = c) (x : E) : h.peirceOne c x ∈ h.peirce c 1 := by
  rw [h.mem_peirce_one]
  change h.leftMul c _ = _
  simp only [peirceOne, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul]
  linear_combination (norm := module) h.peirce_cubic_apply hc x

theorem peirceHalf_mem (hc : prod c c = c) (x : E) :
    h.peirceHalf c x ∈ h.peirce c (1 / 2) := by
  rw [h.mem_peirce]
  change h.leftMul c _ = _
  simp only [peirceHalf, mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
    map_sub, map_smul]
  linear_combination (norm := module) (-2 : ℝ) • h.peirce_cubic_apply hc x

theorem peirceZero_mem (hc : prod c c = c) (x : E) : h.peirceZero c x ∈ h.peirce c 0 := by
  rw [h.mem_peirce_zero]
  change h.leftMul c _ = _
  simp only [peirceZero, mul_apply_eq_comp, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, map_add, map_sub, map_smul]
  linear_combination (norm := module) h.peirce_cubic_apply hc x

theorem peirce_decomposition (c x : E) :
    h.peirceZero c x + h.peirceHalf c x + h.peirceOne c x = x := by
  simp only [peirceZero, peirceHalf, peirceOne, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  module

/-- The three parts are determined by their sum. -/
theorem peirce_unique {u v w : E} (hu : u ∈ h.peirce c 0) (hv : v ∈ h.peirce c (1 / 2))
    (hw : w ∈ h.peirce c 1) (he : u + v + w = x) :
    h.peirceZero c x = u ∧ h.peirceHalf c x = v ∧ h.peirceOne c x = w := by
  have h₀ : h.leftMul c u = 0 := h.mem_peirce_zero.mp hu
  have hₕ : h.leftMul c v = (1 / 2 : ℝ) • v := h.mem_peirce.mp hv
  have h₁ : h.leftMul c w = w := h.mem_peirce_one.mp hw
  rw [← he]
  simp only [peirceZero, peirceHalf, peirceOne, mul_apply_eq_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_add, h₀, hₕ, h₁, map_zero,
    map_smul]
  exact ⟨by module, by module, by module⟩

theorem commute_of_mem_peirce (hc : prod c c = c) (ha : a = 0 ∨ a = 1)
    (hx : x ∈ h.peirce c a) : Commute (h.leftMul c) (h.leftMul x) := by
  have hp := h.peirce_commute hc x
  rw [h.mem_peirce.mp hx] at hp
  rcases ha with rfl | rfl
  · simpa [Commute, SemiconjBy] using hp
  · simpa [two_smul] using hp

/-- Weight zero or one in the first factor preserves the weight of the second. -/
theorem prod_mem_peirce (hc : prod c c = c) (ha : a = 0 ∨ a = 1)
    (hx : x ∈ h.peirce c a) (hy : y ∈ h.peirce c b) : prod x y ∈ h.peirce c b := by
  have he : prod c (prod x y) = prod x (prod c y) :=
    LinearMap.congr_fun (h.commute_of_mem_peirce hc ha hx).eq y
  rw [h.mem_peirce, he, h.mem_peirce.mp hy, h.smul_right]

theorem prod_peirce_zero_one (hc : prod c c = c) (hx : x ∈ h.peirce c 0)
    (hy : y ∈ h.peirce c 1) : prod x y = 0 := by
  have h₁ := h.mem_peirce_one.mp (h.prod_mem_peirce hc (Or.inl rfl) hx hy)
  have h₀ := h.mem_peirce_zero.mp (h.prod_mem_peirce hc (Or.inr rfl) hy hx)
  rw [h.comm y x, h₁] at h₀
  exact h₀

/-- Products of two half-weight vectors have no half-weight component. -/
theorem peirceHalf_prod_eq_zero (hc : prod c c = c) (hx : x ∈ h.peirce c (1 / 2))
    (hy : y ∈ h.peirce c (1 / 2)) : h.peirceHalf c (prod x y) = 0 := by
  have hp := h.cyclic_commutator x y c
  rw [h.comm y c, h.mem_peirce.mp hx, h.mem_peirce.mp hy, map_smul, map_smul] at hp
  simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc] at hp
  have he : h.leftMul c * h.leftMul (prod x y) = h.leftMul (prod x y) * h.leftMul c := by
    linear_combination (norm := module) hp
  have hr : prod c (prod (prod x y) c) = prod (prod x y) (prod c c) :=
    LinearMap.congr_fun he c
  simp only [peirceHalf, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
    leftMul_apply]
  rw [h.comm (prod x y) c] at hr
  rw [hr, hc, h.comm (prod x y) c, sub_self, smul_zero]

theorem prod_peirce_half_half (hc : prod c c = c) (hx : x ∈ h.peirce c (1 / 2))
    (hy : y ∈ h.peirce c (1 / 2)) : prod x y ∈ h.peirce c 0 ⊔ h.peirce c 1 := by
  have he := h.peirce_decomposition c (prod x y)
  rw [h.peirceHalf_prod_eq_zero hc hx hy, add_zero] at he
  exact Submodule.mem_sup.mpr ⟨_, h.peirceZero_mem hc _, _, h.peirceOne_mem hc _, he⟩

end Optimlib.IsJordanProduct
