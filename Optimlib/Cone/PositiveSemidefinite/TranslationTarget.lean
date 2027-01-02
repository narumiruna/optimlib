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

variable {E : Submodule ℝ (ι → ℝ)} {F : Submodule ℝ (κ → ℝ)}
  {S : Set (EuclideanSpace ℝ ι)} {T : Set (EuclideanSpace ℝ κ)}
  {N H q t : ℝ} {e : EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ κ}
  {c : EuclideanSpace ℝ ι × EuclideanSpace ℝ κ}

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (33). -/
theorem target_expand (u : Frame E S N H q) (v : Frame F T N H q)
    (he : residual E e = e) (hf : residual F f = f) (hc : residual E c.1 = c.1)
    (hc' : residual F c.2 = c.2) (t : ℝ) :
    ∃ b : ι → κ → ℝ, target H t e f c = ∑ i, ∑ j, b i j • rankOne ℝ (u.vec i) (v.vec j) := by
  obtain ⟨a, ha⟩ := u.expand e he
  obtain ⟨b, hb⟩ := v.expand f hf
  obtain ⟨p, hp⟩ := u.expand c.1 hc
  obtain ⟨r, hr⟩ := v.expand c.2 hc'
  refine ⟨fun i j => H ^ 90 * (b j * p i - r j * a i) + t * (b j * a i), ?_⟩
  rw [target, ha, hb, hp, hr]
  conv_rhs => rw [Finset.sum_comm]
  simp only [map_sum, map_smul, sum_apply, smul_apply, add_smul, mul_smul, sub_smul, smul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, (33). -/
theorem target_bound (hH : 1 ≤ H) (hN : 1 ≤ N) (ht : 0 ≤ t) (ht' : t ≤ H ^ 90)
    (he : ‖e‖ ≤ N * H ^ 3) (hf : ‖f‖ ≤ N * H ^ 3) (hc : ‖c.1‖ ≤ 2) (hc' : ‖c.2‖ ≤ 2) :
    ‖target H t e f c‖ ≤ 5 * N ^ 2 * H ^ 96 := by
  let B := N * H ^ 3
  have h : 2 ≤ 2 * B :=
    le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hN (one_le_pow₀ hH))
  have h₁ := hc.trans h
  have h₂ := hc'.trans h
  unfold target
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ H ^ 90),
    Real.norm_of_nonneg ht, norm_rankOne]
  calc
    _ ≤ H ^ 90 * (2 * B * B + B * (2 * B)) + H ^ 90 * (B * B) := by
      gcongr
      refine (norm_sub_le _ _).trans ?_
      rw [norm_rankOne, norm_rankOne]
      gcongr
    _ = _ := by unfold B; ring

/-- Tang and Lim, arXiv:2612.27844, (24), (33). -/
theorem inner_target {x : X} {y : Y} (he : ⟪e, x⟫ = 1) (hf : ⟪f, y⟫ = 1) (c : X × Y) (H t : ℝ) :
    ⟪x, target H t e f c y⟫ = H ^ 90 * (⟪x, c.1⟫ - ⟪c.2, y⟫) + t := by
  simp [target, inner_add_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm e x, he, hf]

end Optimlib.TranslationCount
