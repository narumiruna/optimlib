module

public import Optimlib.Cone.PositiveSemidefinite.TranslationFrame
public import Optimlib.Cone.PositiveSemidefinite.TranslationStability
import Optimlib.Cone.PositiveSemidefinite.TranslationInteger
import Optimlib.Cone.PositiveSemidefinite.TranslationTarget
import Optimlib.Cone.PositiveSemidefinite.TranslationTensor

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open InnerProductSpace
open scoped RealInnerProductSpace

variable {n m : ℕ} {N W q t : ℝ}

local notation "X" => EuclideanSpace ℝ (Fin m)
local notation "Y" => EuclideanSpace ℝ (Sym2 (Fin n))
local notation "H" => W ^ (1 / 100 : ℝ)

private theorem Scale.short (hw : Scale W N) :
    5 * N ^ 2 * (H) ^ 96 + N ^ 3 * (H) ^ 58 ≤ W ^ (0.97 : ℝ) := by
  have hN : 1 ≤ N := by linarith only [hw.poly]
  have hH : 1 ≤ H := by linarith only [hw.eight]
  have hb : 6 * N ^ 3 ≤ H :=
    (mul_le_mul (by norm_num) (pow_le_pow_right₀ hN (by decide : 3 ≤ 8))
      (by positivity) (by norm_num)).trans hw.large
  calc
    _ ≤ 5 * N ^ 3 * (H) ^ 96 + N ^ 3 * (H) ^ 96 := by gcongr <;> norm_num
    _ = 6 * N ^ 3 * (H) ^ 96 := by ring
    _ ≤ H * (H) ^ 96 := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = W ^ (0.97 : ℝ) := by
      rw [← pow_succ', ← Real.rpow_mul_natCast (zero_lt_one.trans hw.width).le]
      norm_num

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (33), (34), (108). -/
theorem round_target {E : Submodule ℝ (Fin m → ℝ)} {F : Submodule ℝ (Sym2 (Fin n) → ℝ)}
    {S : Set X} {T : Set Y} {e : X} {f : Y} {c : X × Y}
    (u : Frame E S N H q) (v : Frame F T N H q) (hw : Scale W N) (hq : 0 < q)
    (hd : (Fintype.card (Fin m) : ℝ) * Fintype.card (Sym2 (Fin n)) ≤ N)
    (he : Direction E (N * (H) ^ 3) e) (hf : Direction F (N * (H) ^ 3) f)
    (hc : residual E c.1 = c.1) (hc' : residual F c.2 = c.2)
    (h₁ : ‖c.1‖ ≤ 2) (h₂ : ‖c.2‖ ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ (H) ^ 90) :
    ∃ z : Shift n m, shiftMap z ∈ annihilator E F ∧ ‖shiftMap z‖ ≤ W ^ (0.97 : ℝ) ∧
      let D := shiftMap z - target H t e f c
      (∀ x ∈ S, ‖D.adjoint x‖ ≤ N ^ 3 * (H) ^ 60 / q) ∧
      (∀ y ∈ T, ‖D y‖ ≤ N ^ 3 * (H) ^ 60 / q) ∧
      ∀ x ∈ S, ∀ y ∈ T, |⟪x, D y⟫| ≤ H / 2 * ((H) ^ 62 / q ^ 2) := by
  have hN : 1 ≤ N := by linarith only [hw.poly]
  have hH : 1 ≤ H := by linarith only [hw.eight]
  obtain ⟨b, hb⟩ := target_expand (c := c) u v he.residual_eq hf.residual_eq hc hc' t
  let a i j := round (b i j)
  obtain ⟨z, hz, heq⟩ := tensor_shift u v a
  let p i j := (a i j : ℝ) - b i j
  have h (i j) : |p i j| ≤ 1 := by
    unfold p a
    rw [abs_sub_comm]
    exact (abs_sub_round _).trans (by norm_num)
  have heq' : shiftMap z - target H t e f c =
      ∑ i, ∑ j, p i j • rankOne ℝ (u.vec i) (v.vec j) := by
    simp only [hb, heq, p, sub_smul, Finset.sum_sub_distrib]
  have ha := tensor_bounds u v (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hN) hq hd p h
  dsimp only at ha
  rw [← heq'] at ha
  refine ⟨z, hz, ?_, ha.2.1, ha.2.2.1, fun x hx y hy => (ha.2.2.2 x hx y hy).trans ?_⟩
  · refine (norm_le_norm_add_norm_sub (target H t e f c) (shiftMap z)).trans ?_
    rw [norm_sub_rev]
    exact (add_le_add (target_bound hH hN ht ht' he.2.1 hf.2.1 h₁ h₂) ha.1).trans hw.short
  · exact mul_le_mul_of_nonneg_right (by linarith only [hw.control, show 0 ≤ N ^ 3 by positivity])
      (by positivity)

end Optimlib.TranslationCount
