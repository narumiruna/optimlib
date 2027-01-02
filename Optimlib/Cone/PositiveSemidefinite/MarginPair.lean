module

public import Optimlib.Cone.PositiveSemidefinite.RestrictedMargin

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {n m : ℕ} [NeZero n] {B ε : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "E" => EuclideanSpace ℝ (Fin m)

/-- Tang and Lim (2026), arXiv:2612.27844, equations (4) and (83). -/
def PrimalMarginPair (A : S →L[ℝ] E) (b x : E) (Y : S) : Prop :=
  ‖x.ofLp‖ = 1 ∧ min (A.adjoint x).minEigenvalue (-⟪b, x⟫) = sdpPrimalMargin A b ∧
    ∃ (Z : S) (u : ℝ), Z.toMatrix.PosSemidef ∧ 0 ≤ u ∧ ⟪(1 : S), Z⟫ + u = 1 ∧
      ∑ i, |A Z i - u * b i| = max (sdpPrimalMargin A b) 0 ∧
      0 < ⟪(1 : S), Z⟫ ∧ Y = ⟪(1 : S), Z⟫⁻¹ • Z

/-- Tang and Lim (2026), arXiv:2612.27844, equations (135) and (139). -/
def DualMarginPair (A : S →L[ℝ] E) (c : S) (x : E) (Y : S) : Prop :=
  Y.toMatrix.PosSemidef ∧ ⟪(1 : S), Y⟫ = 1 ∧
    max ⟪c, Y⟫ 0 + ∑ i, |A Y i| = max (sdpDualMargin A c) 0 ∧
    ∃ (t : ℝ) (v : E), 0 ≤ t ∧ ‖(t, v.ofLp)‖ = 1 ∧
      (t • c + A.adjoint v).minEigenvalue = sdpDualMargin A c ∧
      0 < ‖v.ofLp‖ ∧ x = ‖v.ofLp‖⁻¹ • v

variable {A A' : SymmetricMatrix (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {b x x' : EuclideanSpace ℝ (Fin m)} {c Y Y' : SymmetricMatrix (Fin n)}

theorem PrimalMarginPair.norm_eq_one (h : PrimalMarginPair A b x Y) : ‖x.ofLp‖ = 1 := h.1

theorem PrimalMarginPair.posSemidef (h : PrimalMarginPair A b x Y) : Y.toMatrix.PosSemidef := by
  obtain ⟨Z, _, hZ, _, _, _, hν, rfl⟩ := h.2.2
  rw [SymmetricMatrix.toMatrix_smul]
  exact hZ.smul (inv_pos.mpr hν).le

theorem PrimalMarginPair.trace_eq_one (h : PrimalMarginPair A b x Y) : Y.toMatrix.trace = 1 := by
  obtain ⟨Z, _, _, _, _, _, hν, rfl⟩ := h.2.2
  have ht : Z.toMatrix.trace = ⟪(1 : S), Z⟫ := by
    rw [SymmetricMatrix.inner_eq_trace, SymmetricMatrix.toMatrix_one, Matrix.one_mul]
  rw [SymmetricMatrix.toMatrix_smul, Matrix.trace_smul, smul_eq_mul, ht, inv_mul_cancel₀ hν.ne']

theorem DualMarginPair.norm_eq_one (h : DualMarginPair A c x Y) : ‖x.ofLp‖ = 1 := by
  obtain ⟨_, v, _, _, _, hμ, rfl⟩ := h.2.2.2
  exact norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hμ)

theorem DualMarginPair.posSemidef (h : DualMarginPair A c x Y) : Y.toMatrix.PosSemidef := h.1

theorem DualMarginPair.trace_eq_one (h : DualMarginPair A c x Y) : Y.toMatrix.trace = 1 := by
  simpa only [SymmetricMatrix.inner_eq_trace, SymmetricMatrix.toMatrix_one, Matrix.one_mul]
    using h.2.1

theorem exists_primalMarginPair [NeZero m] (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hf : |sdpPrimalMargin A b| ≤ ε) :
    ∃ x Y, PrimalMarginPair A b x Y ∧ ‖x.ofLp‖ = 1 ∧ Y.toMatrix.trace = 1 := by
  have he : sdpPrimalMarginOn A b ⊤ = sdpPrimalMargin A b := by
    simp [sdpPrimalMarginOn, sdpPrimalMargin]
  obtain ⟨x, _, Z, u, hx, hm, _, _, hZ, hu, ht, hr, hr', _⟩ :=
    exists_sdpPrimalMarginOn_witnesses top_ne_bot hε ((abs_le.mp hf).1.trans_eq he.symm)
      (le_of_abs_le hf)
  have hν := sdpPrimalMargin_trace_lower_bound hB hε' hA hb hZ hu ht hr'
  have h : PrimalMarginPair A b x (⟪(1 : S), Z⟫⁻¹ • Z) :=
    ⟨hx, hm.trans he, Z, u, hZ, hu, ht, hr, lt_of_lt_of_le (by positivity) hν, rfl⟩
  exact ⟨_, _, h, h.norm_eq_one, h.trace_eq_one⟩

theorem exists_dualMarginPair (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hc : c.minEigenvalue ≤ -B⁻¹) (hf : |sdpDualMargin A c| ≤ ε) :
    ∃ x Y, DualMarginPair A c x Y ∧ ‖x.ofLp‖ = 1 ∧ Y.toMatrix.trace = 1 := by
  have he : sdpDualMarginOn A c ⊤ = sdpDualMargin A c := by
    simp [sdpDualMarginOn, sdpDualMargin]
  obtain ⟨v, _, Y, t, ht, _, hv, hm, _, hY, htr, hr, _, _⟩ :=
    exists_sdpDualMarginOn_witnesses hε ((abs_le.mp hf).1.trans_eq he.symm) (le_of_abs_le hf)
  have hm' := hm.trans he
  have hμ := sdpDualMargin_norm_lower_bound hB hε' hA hc ht hv ((abs_le.mp hf).1.trans_eq hm'.symm)
  have h : DualMarginPair A c (‖v.ofLp‖⁻¹ • v) Y :=
    ⟨hY, htr, hr, t, v, ht, hv, hm', lt_of_lt_of_le (by positivity) hμ, rfl⟩
  exact ⟨_, _, h, h.norm_eq_one, h.trace_eq_one⟩

theorem PrimalMarginPair.residual_le (h : PrimalMarginPair A b x Y)
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hf : |sdpPrimalMargin A b| ≤ ε) :
    ∃ u : ℝ, 0 ≤ u ∧ ∑ i, |A Y i - u * b i| ≤ 4 * B ^ 2 * ε := by
  obtain ⟨Z, u, hZ, hu, ht, hr, hν, rfl⟩ := h.2.2
  have hr' := hr.le.trans (max_le (le_of_abs_le hf) hε)
  have hl := sdpPrimalMargin_trace_lower_bound hB hε' hA hb hZ hu ht hr'
  exact ⟨_, mul_nonneg (inv_pos.mpr hν).le hu,
    sdpMargin_normalized_residual_le (zero_lt_one.trans_le hB) hε hl hr'⟩

theorem DualMarginPair.residual_le (h : DualMarginPair A c x Y)
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hf : |sdpDualMargin A c| ≤ ε) :
    ∑ i, |A Y i| ≤ 4 * B ^ 2 * ε := by
  have hr := h.2.2.1.le.trans (max_le (le_of_abs_le hf) hε)
  exact ((le_add_of_nonneg_left (le_max_right _ _)).trans hr).trans
    (le_mul_of_one_le_left hε (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)))

private theorem shifted_posSemidef_of_margin {M : S} (hm : -ε ≤ M.minEigenvalue) :
    (M + ε • (1 : S)).toMatrix.PosSemidef := by
  simpa only [neg_smul, sub_neg_eq_add] using (M.le_minEigenvalue_iff _).mp hm

/-- Tang and Lim (2026), arXiv:2612.27844, equation (84). -/
theorem PrimalMarginPair.cross_le (h : PrimalMarginPair A b x Y) (h' : PrimalMarginPair A' b x' Y')
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hf : |sdpPrimalMargin A b| ≤ ε) (hf' : |sdpPrimalMargin A' b| ≤ ε) :
    ⟪x', (A - A') Y⟫ ≤ 16 * B ^ 4 * ε := by
  obtain ⟨Z, u, hZ, hu, ht, hr, _, rfl⟩ := h.2.2
  obtain ⟨hm, hb'⟩ := le_min_iff.mp ((abs_le.mp hf').1.trans_eq h'.2.1.symm)
  have hr' := hr.le.trans (max_le (le_of_abs_le hf) hε)
  have hν := sdpPrimalMargin_trace_lower_bound hB hε' hA hb hZ hu ht hr'
  have hμ : 1 / (2 * B ^ 2) ≤ ‖x'.ofLp‖ := by
    rw [h'.norm_eq_one]
    exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB))
  have hp := sdpPrimalMargin_product_le (A' := A') h'.norm_eq_one.le (neg_le_neg_iff.mp hb') hu ht hr'
  obtain ⟨hl, hu'⟩ := sdpMargin_normalized_cross_le (zero_lt_one.trans_le hB) hε hμ hν
    (shifted_posSemidef_of_margin hm) hZ hp
  simpa only [h'.norm_eq_one, inv_one, one_smul] using hl.trans hu'

/-- Tang and Lim (2026), arXiv:2612.27844, equation (140). -/
theorem DualMarginPair.cross_le (h : DualMarginPair A c x Y) (h' : DualMarginPair A' c x' Y')
    (hB : 1 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / (2 * B))
    (hA' : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A' Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hc : c.minEigenvalue ≤ -B⁻¹) (hf : |sdpDualMargin A c| ≤ ε) (hf' : |sdpDualMargin A' c| ≤ ε) :
    ⟪x', (A - A') Y⟫ ≤ 16 * B ^ 4 * ε := by
  obtain ⟨t, v, ht, hv, he, _, rfl⟩ := h'.2.2.2
  have hm := (abs_le.mp hf').1.trans_eq he.symm
  have hr := h.2.2.1.le.trans (max_le (le_of_abs_le hf) hε)
  have hμ := sdpDualMargin_norm_lower_bound hB hε' hA' hc ht hv hm
  have hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫ := by
    rw [h.2.1]
    exact div_le_self zero_le_one (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB))
  have hp := sdpDualMargin_product_le (A' := A') (x := v) ht hv.le h.2.1 hr
  obtain ⟨hl, hu⟩ := sdpMargin_normalized_cross_le (zero_lt_one.trans_le hB) hε hμ hν
    (shifted_posSemidef_of_margin hm) h.posSemidef hp
  simpa only [h.2.1, inv_one, one_smul] using hl.trans hu

end Optimlib
