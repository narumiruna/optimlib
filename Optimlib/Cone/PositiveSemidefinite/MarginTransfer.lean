module

public import Optimlib.Analysis.HeightRange
public import Optimlib.Cone.PositiveSemidefinite.RestrictedMargin
import Optimlib.Convex.DualNorm

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {b x y : EuclideanSpace ℝ κ}
  {c : SymmetricMatrix ι} {E : Submodule ℝ (κ → ℝ)} {t B ε τ : ℝ}

private theorem exists_nearby_of_normalized_approx (hx : ‖x.ofLp‖ ≤ 1)
    (happ : HeightRange.Approximates τ (‖x.ofLp‖⁻¹ • x) E) :
    ∃ y ∈ E.map (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap,
      ‖(y - x).ofLp‖ ≤ τ := by
  obtain ⟨z, hz, hd⟩ := happ
  refine ⟨‖x.ofLp‖ • WithLp.toLp 2 z, Submodule.smul_mem _ _ ⟨z, hz, rfl⟩, ?_⟩
  have he : ‖x.ofLp‖ • ‖x.ofLp‖⁻¹ • x = x := by
    by_cases h : x = 0
    · simp [h]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr ((WithLp.ofLp_eq_zero 2).not.mpr h)) x
  have h : ‖‖x.ofLp‖ • (‖x.ofLp‖⁻¹ • x - WithLp.toLp 2 z)‖ ≤ τ := by
    rw [norm_smul, norm_norm]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hd
  rw [smul_sub, he, norm_sub_rev] at h
  exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans h)).mpr fun i =>
    (PiLp.norm_apply_le _ i).trans h

private theorem abs_inner_le_of_sum_abs_le {K : ℝ} (hb : ∑ i, |b i| ≤ K)
    (hx : ‖x.ofLp‖ ≤ τ) : |⟪b, x⟫| ≤ K * τ := by
  have h := abs_inner_le_dualNorm_mul (VectorNorm.linfty κ) b x
  rw [dualNorm_linfty] at h
  change |⟪b, x⟫| ≤ (∑ i, |b i|) * ‖x.ofLp‖ at h
  exact h.trans (mul_le_mul hb hx (norm_nonneg _) (le_trans (by positivity) hb))

private theorem rescale_lower_bound {a r z : ℝ} (hτ : τ < 1) (hr : 1 - τ ≤ r)
    (ha : 0 ≤ a) (hz : -a ≤ z) : -a / (1 - τ) ≤ r⁻¹ * z := by
  rw [div_eq_inv_mul]
  exact (mul_le_mul_of_nonpos_right (inv_anti₀ (sub_pos.mpr hτ) hr) (neg_nonpos.mpr ha)).trans
    (mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr ((sub_pos.mpr hτ).le.trans hr)))

theorem minEigenvalue_add_adjoint_lower (M : S)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hx : ‖x.ofLp‖ ≤ τ) : M.minEigenvalue - B * τ ≤ (M + A.adjoint x).minEigenvalue := by
  obtain ⟨Y, hY, ht, _, he⟩ := (A.adjoint x).exists_trace_minimizer
  have hs := hA Y hY
  rw [ht, mul_one] at hs
  refine le_trans ?_ (M.add_le_minEigenvalue_add _)
  rw [sub_eq_add_neg, add_le_add_iff_left, ← he, ContinuousLinearMap.adjoint_inner_left,
    real_inner_comm]
  exact neg_le_of_abs_le (abs_inner_le_of_sum_abs_le hs hx)

variable [Nonempty κ]

private theorem rescaled_minEigenvalue_lower {M : S} {r : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hτ : τ < 1)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hl : -ε ≤ M.minEigenvalue) (hxy : ‖(y - x).ofLp‖ ≤ τ) (hr : 1 - τ ≤ r) :
    -(ε + Fintype.card κ * B * τ) / (1 - τ) ≤
      (r⁻¹ • (M + A.adjoint (y - x))).minEigenvalue := by
  have hτ₀ := (norm_nonneg _).trans hxy
  have hm : B ≤ Fintype.card κ * B :=
    le_mul_of_one_le_left hB (Nat.one_le_cast.mpr Fintype.card_pos)
  refine (rescale_lower_bound hτ hr (by positivity) ?_).trans
    (SymmetricMatrix.mul_le_minEigenvalue_smul _ (inv_nonneg.mpr ((sub_pos.mpr hτ).le.trans hr)))
  rw [neg_add, ← sub_eq_add_neg]
  exact (sub_le_sub hl (mul_le_mul_of_nonneg_right hm hτ₀)).trans
    (minEigenvalue_add_adjoint_lower M hA hxy)

theorem sdpPrimalMarginOn_lower_of_approx_general
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hτ : τ < 1)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hx : ‖x.ofLp‖ = 1) (hb : ‖b.ofLp‖ ≤ B)
    (hl : -ε ≤ min (A.adjoint x).minEigenvalue (-⟪b, x⟫))
    (happ : HeightRange.Approximates τ (‖x.ofLp‖⁻¹ • x) E) :
    -(ε + Fintype.card κ * B * τ) / (1 - τ) ≤
      sdpPrimalMarginOn A b (E.map (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap) := by
  obtain ⟨y, hy, hxy⟩ := exists_nearby_of_normalized_approx hx.le happ
  have hr : 1 - τ ≤ ‖y.ofLp‖ := by
    rw [← hx, sub_le_comm]
    rw [WithLp.ofLp_sub, norm_sub_rev] at hxy
    exact (norm_sub_norm_le _ _).trans hxy
  have hy₀ := norm_pos_iff.mp ((sub_pos.mpr hτ).trans_le hr)
  have hE := (Submodule.ne_bot_iff _).mpr ⟨y, hy, (WithLp.ofLp_eq_zero 2).not.mp hy₀⟩
  refine le_trans ?_ ((isGreatest_sdpPrimalMarginOn A b hE).2
    (Set.mem_image_of_mem _ (x := ‖y.ofLp‖⁻¹ • y)
      ⟨Submodule.smul_mem _ _ hy, norm_smul_inv_norm (𝕜 := ℝ) hy₀⟩))
  obtain ⟨hm, hb'⟩ := le_min_iff.mp hl
  refine le_min ?_ ?_
  · simpa only [map_smul, map_sub, add_sub_cancel] using
      rescaled_minEigenvalue_lower hB hε hτ hA hm hxy hr
  · have hs : ∑ i, |b i| ≤ Fintype.card κ * B := by
      simpa only [Finset.card_univ, nsmul_eq_mul] using
        Finset.sum_le_card_nsmul Finset.univ (fun i => |b i|) B
          (fun i _ => (norm_le_pi_norm b.ofLp i).trans hb)
    have hd := le_of_abs_le (abs_inner_le_of_sum_abs_le hs hxy)
    rw [inner_sub_right] at hd
    rw [real_inner_smul_right, ← mul_neg]
    have hτ₀ := (norm_nonneg _).trans hxy
    exact rescale_lower_bound hτ hr (by positivity) (by linarith only [hd, hb'])

theorem sdpDualMarginOn_lower_of_approx_general
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hτ : τ < 1)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (ht : 0 ≤ t) (hx : ‖(t, x.ofLp)‖ = 1)
    (hl : -ε ≤ (t • c + A.adjoint x).minEigenvalue)
    (happ : HeightRange.Approximates τ (‖x.ofLp‖⁻¹ • x) E) :
    -(ε + Fintype.card κ * B * τ) / (1 - τ) ≤
      sdpDualMarginOn A c (E.map (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap) := by
  obtain ⟨y, hy, hxy⟩ :=
    exists_nearby_of_normalized_approx ((norm_snd_le (t, x.ofLp)).trans_eq hx) happ
  have hr : 1 - τ ≤ ‖(t, y.ofLp)‖ := by
    rw [← hx, sub_le_comm]
    refine (norm_sub_norm_le _ _).trans ?_
    rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
      norm_sub_rev, ← WithLp.ofLp_sub]
    exact hxy
  have hr₀ := (sub_pos.mpr hτ).trans_le hr
  let r := ‖(t, y.ofLp)‖
  refine le_trans ?_ ((isGreatest_sdpDualMarginOn A c _).2
    (Set.mem_image_of_mem _ (x := (r⁻¹ * t, r⁻¹ • y))
      ⟨Submodule.smul_mem _ _ hy, mul_nonneg (inv_nonneg.mpr hr₀.le) ht,
        norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hr₀)⟩))
  simpa only [map_smul, map_sub, add_assoc, add_sub_cancel, smul_add, smul_smul] using
    rescaled_minEigenvalue_lower hB hε hτ hA hl hxy hr

private theorem margin_transfer_bound {m : ℝ} (hB : 16 ≤ B) (hm : m ≤ B) :
    (B ^ 60)⁻¹ < 1 ∧
      -(B ^ 56)⁻¹ ≤ -((B ^ 160)⁻¹ + m * B * (B ^ 60)⁻¹) / (1 - (B ^ 60)⁻¹) := by
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hτ : (B ^ 60)⁻¹ ≤ 1 / 2 := by
    field_simp
    exact (show 2 ≤ B by linarith).trans (le_self_pow₀ hB₁ (by decide))
  have hε : (B ^ 160)⁻¹ ≤ B * B * (B ^ 60)⁻¹ := by
    field_simp
    exact one_le_pow₀ hB₁
  refine ⟨by linarith, ?_⟩
  rw [neg_div, neg_le_neg_iff]
  refine (div_le_div₀ (c := 2 * (B * B * (B ^ 60)⁻¹)) (d := 1 / 2)
    (by positivity) ?_ (by norm_num) (by linarith)).trans ?_
  · rw [two_mul]
    exact add_le_add hε (by gcongr)
  · field_simp
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2

theorem sdpPrimalMarginOn_lower_of_approx
    (hB : 16 ≤ B) (hm : (Fintype.card κ : ℝ) ≤ B)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hx : ‖x.ofLp‖ = 1) (hb : ‖b.ofLp‖ ≤ B)
    (hl : -(B ^ 160)⁻¹ ≤ min (A.adjoint x).minEigenvalue (-⟪b, x⟫))
    (happ : HeightRange.Approximates ((B ^ 60)⁻¹) (‖x.ofLp‖⁻¹ • x) E) :
    -(B ^ 56)⁻¹ ≤
      sdpPrimalMarginOn A b (E.map (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap) := by
  obtain ⟨hτ, h⟩ := margin_transfer_bound hB hm
  have hB₀ : 0 ≤ B := by linarith
  exact h.trans (sdpPrimalMarginOn_lower_of_approx_general hB₀ (by positivity) hτ hA hx hb hl happ)

theorem sdpDualMarginOn_lower_of_approx
    (hB : 16 ≤ B) (hm : (Fintype.card κ : ℝ) ≤ B)
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (ht : 0 ≤ t) (hx : ‖(t, x.ofLp)‖ = 1)
    (hl : -(B ^ 160)⁻¹ ≤ (t • c + A.adjoint x).minEigenvalue)
    (happ : HeightRange.Approximates ((B ^ 60)⁻¹) (‖x.ofLp‖⁻¹ • x) E) :
    -(B ^ 56)⁻¹ ≤
      sdpDualMarginOn A c (E.map (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap) := by
  obtain ⟨hτ, h⟩ := margin_transfer_bound hB hm
  have hB₀ : 0 ≤ B := by linarith
  exact h.trans (sdpDualMarginOn_lower_of_approx_general hB₀ (by positivity) hτ hA ht hx hl happ)

end Optimlib
