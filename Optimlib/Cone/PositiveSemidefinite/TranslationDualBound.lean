module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι

private theorem weighted_error {V : Submodule ℝ (EuclideanSpace ℝ ι)} {u e a : X} {s : ℝ}
    (hu : u ∈ V) (he : e ∈ V) (ha : a ∈ V) (hae : ⟪a, e⟫ = 1) (hna : ‖a‖ ≤ 1) (hs : 0 ≤ s)
    (hb : ∀ v ∈ V, ⟪a, v⟫ = 0 → |⟪u, v⟫| ≤ s * ‖v‖) :
    ‖u - ⟪u, e⟫ • a‖ ≤ s * (1 + ‖e‖) := by
  let w := u - ⟪u, e⟫ • a
  have hw : w ∈ V := V.sub_mem hu (V.smul_mem _ ha)
  let v := w - ⟪a, w⟫ • e
  have hv := hb v (V.sub_mem hw (V.smul_mem _ he)) (by
    simp only [v, inner_sub_right, real_inner_smul_right, hae, mul_one, sub_self])
  have hinner : ⟪u, v⟫ = ⟪w, w⟫ := by
    dsimp only [v, w]
    rw [inner_sub_right, real_inner_smul_right, inner_sub_left, real_inner_smul_left, mul_comm]
  rw [hinner, abs_of_nonneg real_inner_self_nonneg, real_inner_self_eq_norm_sq, sq] at hv
  change ‖w‖ ≤ _
  by_cases hw₀ : w = 0
  · rw [hw₀, norm_zero]
    positivity
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hw₀)
  rw [mul_assoc]
  refine hv.trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hs)
  rw [norm_smul, Real.norm_eq_abs, add_mul, one_mul, mul_comm ‖e‖]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm a w).trans
    (mul_le_of_le_one_left (norm_nonneg _) hna)) (norm_nonneg _))

private theorem close_natAbs {E : Submodule ℝ (ι → ℝ)} {H : ℝ} {a : X} {z : ι → ℤ} {k : ℤ}
    (h : ‖residual E (WithLp.toLp 2 (integerPoint z)) - (k : ℝ) • a‖ ≤ (H ^ 25)⁻¹) :
    Close H E a k.natAbs := by
  rcases le_total 0 k with hk | hk
  · refine ⟨z, ?_⟩
    rw [Nat.cast_natAbs, abs_of_nonneg hk, norm_sub_rev]
    exact h
  · refine ⟨-z, ?_⟩
    have hz : integerPoint (-z) = -integerPoint z := by ext; simp [integerPoint]
    change ‖(k.natAbs : ℝ) • a - residual E (WithLp.toLp 2 (integerPoint (-z)))‖ ≤ _
    rw [Nat.cast_natAbs, abs_of_nonpos hk, Int.cast_neg, neg_smul, hz, WithLp.toLp_neg,
      residual, map_neg, neg_sub_neg]
    exact h

/-- Tang and Lim, arXiv:2612.27844, Appendix C.2, before (107). -/
theorem weighted_separation {E : Submodule ℝ (ι → ℝ)} {W : ℝ} {e a : X} {q : ℕ}
    (hW : 1 < W) (hH : 8 ≤ W ^ (1 / 100 : ℝ))
    (hE : RationalSubspace.IsRational E) (hs : Stable W E)
    (he : Direction E ((W ^ (1 / 100 : ℝ)) ^ (4 : ℕ) / 4) e)
    (ha : Normalized E e a) (hq : 1 ≤ q)
    (hmin : ∀ t : ℕ, 1 ≤ t → t < q → ¬ Close (W ^ (1 / 100 : ℝ)) E a t)
    (z : ι → ℤ) (hz : integerPoint z ∉ E) :
    let H := W ^ (1 / 100 : ℝ)
    ∃ v : X, residual E v = v ∧ v ≠ 0 ∧
      (H ^ 29)⁻¹ * ‖v‖ + (q : ℝ) * (H ^ 31)⁻¹ * |⟪a, v⟫| ≤
        |⟪WithLp.toLp 2 (integerPoint z), v⟫| := by
  intro H
  let V := (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ
  let x : X := WithLp.toLp 2 (integerPoint z)
  let u := V.starProjection x
  have heV : e ∈ V := by
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨y, hy, rfl⟩
    exact he.2.2 _ hy
  have haV : a ∈ V := Submodule.starProjection_eq_self_iff.mp ha.1
  have hae : ⟪a, e⟫ = 1 := (real_inner_comm _ _).trans ha.2.1
  have hinner (v : X) (hv : v ∈ V) : ⟪u, v⟫ = ⟪x, v⟫ := by
    simp only [u, V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hv]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ⟪u, e⟫ = (k : ℝ) := by
    choose b hb using he.1
    refine ⟨∑ i, z i * b i, ?_⟩
    rw [hinner e heV]
    simp [PiLp.inner_apply, x, integerPoint, hb, mul_comm]
  by_contra hnot
  have hb (v : X) (hv : v ∈ V) :
      |⟪u, v⟫| ≤ (H ^ 29)⁻¹ * ‖v‖ + q * (H ^ 31)⁻¹ * |⟪a, v⟫| := by
    rw [hinner v hv]
    by_cases hv₀ : v = 0
    · simp [hv₀]
    exact le_of_not_ge fun h => hnot ⟨v, Submodule.starProjection_eq_self_iff.mpr hv, hv₀, h⟩
  have hH₁ : 1 < H := by linarith only [hH]
  have hscale : (H ^ 29)⁻¹ * (1 + ‖e‖) ≤ (H ^ 25)⁻¹ := by
    have h₄ : 8 ≤ H ^ 4 := hH.trans (le_self_pow₀ hH₁.le (by decide))
    rw [inv_mul_le_iff₀ (by positivity), show H ^ 29 = H ^ 4 * H ^ 25 from pow_add H 4 25,
      mul_inv_cancel_right₀ (by positivity)]
    linarith only [h₄, he.2.1]
  have hlt : k.natAbs < q := by
    apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_natAbs, Int.cast_abs, ← hk]
    have h := hb e heV
    rw [hae, abs_one, mul_one] at h
    have hsmall (m : ℕ) (hm : m ≠ 0) : (H ^ m)⁻¹ ≤ (8 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (hH.trans (le_self_pow₀ hH₁.le hm))
    have h₁ : (H ^ 29)⁻¹ * ‖e‖ ≤ (8 : ℝ)⁻¹ :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)).trans
        (hscale.trans (hsmall 25 (by decide)))
    have h₂ := mul_le_mul_of_nonneg_left (hsmall 31 (by decide)) (Nat.cast_nonneg (α := ℝ) q)
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith only [h, h₁, h₂, hq']
  have herr : ‖u - (k : ℝ) • a‖ ≤ (H ^ 25)⁻¹ := by
    rw [← hk]
    refine le_trans (weighted_error (V.starProjection_apply_mem x) heV haV hae ha.2.2
      (by positivity) ?_) hscale
    intro v hv hav
    simpa only [hav, abs_zero, mul_zero, add_zero] using hb v hv
  have hk₀ : k ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_smul, sub_zero] at herr
    have hu : residual E x ≠ 0 := by
      intro h
      have hsub := sub_residual_mem E x
      rw [h, sub_zero] at hsub
      exact hz hsub
    have h₃ : (H ^ 3)⁻¹ = W ^ (-0.03 : ℝ) := by
      have hW' := (zero_lt_one.trans hW).le
      dsimp only [H]
      rw [Real.rpow_neg hW', ← Real.rpow_mul_natCast hW']
      norm_num
    have hl := h₃.le.trans (hs.projected_lower hW hE (z := z) hu)
    apply not_lt_of_ge (hl.trans herr)
    exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr (pow_lt_pow_right₀ hH₁ (by decide))
  exact hmin k.natAbs (Int.natAbs_pos.mpr hk₀) hlt (close_natAbs (z := z) herr)

end Optimlib.TranslationCount
