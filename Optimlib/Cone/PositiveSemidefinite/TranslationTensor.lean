module

public import Optimlib.Cone.PositiveSemidefinite.TranslationFrame

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open InnerProductSpace
open scoped RealInnerProductSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

local notation "X" => EuclideanSpace ℝ ι
local notation "Y" => EuclideanSpace ℝ κ

private theorem norm_tensor_sum_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ι → κ → Z} {b : ι → κ → ℝ} {N C : ℝ}
    (hc : (Fintype.card ι : ℝ) * Fintype.card κ ≤ N) (hb : ∀ i j, |b i j| ≤ 1)
    (hC : 0 ≤ C) (hf : ∀ i j, ‖f i j‖ ≤ C) :
    ‖∑ i, ∑ j, b i j • f i j‖ ≤ N * C := by
  calc
    _ ≤ ∑ _ : ι, ∑ _ : κ, C := by
      refine norm_sum_le_of_le _ fun i _ => norm_sum_le_of_le _ fun j _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hb i j)).trans (hf i j)
    _ ≤ N * C := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hc hC

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (108). -/
theorem tensor_bounds
    {E : Submodule ℝ (ι → ℝ)} {F : Submodule ℝ (κ → ℝ)} {S : Set X} {T : Set Y}
    {N H q : ℝ} (u : Frame E S N H q) (v : Frame F T N H q)
    (hH : 0 < H) (hN : 0 < N) (hq : 0 < q)
    (hc : (Fintype.card ι : ℝ) * Fintype.card κ ≤ N)
    (b : ι → κ → ℝ) (hb : ∀ i j, |b i j| ≤ 1) :
    let D := ∑ i, ∑ j, b i j • rankOne ℝ (u.vec i) (v.vec j)
    ‖D‖ ≤ N ^ 3 * H ^ 58 ∧
    (∀ x ∈ S, ‖D.adjoint x‖ ≤ N ^ 3 * H ^ 60 / q) ∧
    (∀ y ∈ T, ‖D y‖ ≤ N ^ 3 * H ^ 60 / q) ∧
    ∀ x ∈ S, ∀ y ∈ T, |⟪x, D y⟫| ≤ N ^ 3 * (H ^ 62 / q ^ 2) := by
  intro D
  have hmix : N * (N * H ^ 31 / q * (N * H ^ 29)) = N ^ 3 * H ^ 60 / q := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (norm_tensor_sum_le hc hb (C := N * H ^ 29 * (N * H ^ 29))
      (by positivity) ?_).trans_eq (by ring)
    intro i j
    rw [norm_rankOne]
    exact mul_le_mul (u.bound i).2.1 (v.bound j).2.1 (norm_nonneg _) (by positivity)
  · intro x hx
    simp only [D, map_sum, map_smulₛₗ, RCLike.conj_to_real, adjoint_rankOne, sum_apply, smul_apply]
    rw [← hmix]
    refine norm_tensor_sum_le hc hb (by positivity) ?_
    intro i j
    rw [rankOne_apply, norm_smul, Real.norm_eq_abs, real_inner_comm x]
    exact mul_le_mul (u.small i x hx) (v.bound j).2.1 (norm_nonneg _) (by positivity)
  · intro y hy
    simp only [D, sum_apply, smul_apply]
    rw [← hmix]
    refine norm_tensor_sum_le hc hb (by positivity) ?_
    intro i j
    rw [rankOne_apply, norm_smul, Real.norm_eq_abs, real_inner_comm y]
    exact mul_le_mul (v.small j y hy) (u.bound i).2.1 (norm_nonneg _) (by positivity)
  · intro x hx y hy
    rw [← Real.norm_eq_abs]
    simp only [D, sum_apply, smul_apply, inner_sum, real_inner_smul_right]
    refine (norm_tensor_sum_le hc hb (C := N * H ^ 31 / q * (N * H ^ 31 / q))
      (by positivity) ?_).trans_eq (by ring)
    intro i j
    rw [inner_right_rankOne_apply, Real.norm_eq_abs, abs_mul, real_inner_comm y]
    exact mul_le_mul (u.small i x hx) (v.small j y hy) (abs_nonneg _) (by positivity)

end Optimlib.TranslationCount
