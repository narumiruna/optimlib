module

public import Optimlib.Cone.PositiveSemidefinite.Feasibility
public import Optimlib.Cone.PositiveSemidefinite.TraceMin
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

set_option autoImplicit false

open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι
local notation "E" => EuclideanSpace ℝ κ

variable {A A' : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {b x : EuclideanSpace ℝ κ}
  {c Y Z : SymmetricMatrix ι} {t u B ε : ℝ}

private theorem inner_le_norm_mul_sum_abs (x v : E) :
    ⟪x, v⟫ ≤ ‖x.ofLp‖ * ∑ i, |v i| := by
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Real.inner_apply]
  exact (le_abs_self _).trans ((abs_mul _ _).le.trans
    (mul_le_mul_of_nonneg_right (norm_le_pi_norm x.ofLp i) (abs_nonneg _)))

private theorem inner_le_sum_abs_of_norm_le_one (hx : ‖x.ofLp‖ ≤ 1) (v : E) :
    ⟪x, v⟫ ≤ ∑ i, |v i| :=
  (inner_le_norm_mul_sum_abs x v).trans (mul_le_of_le_one_left (by positivity) hx)

/-- Tang and Lim (2026), arXiv:2612.27844, equation (84). -/
theorem sdpPrimalMargin_product_le (hx : ‖x.ofLp‖ ≤ 1) (hb : ⟪b, x⟫ ≤ ε) (hu : 0 ≤ u)
    (htr : ⟪(1 : S), Y⟫ + u = 1) (hr : ∑ i, |A Y i - u * b i| ≤ ε) :
    ⟪A'.adjoint x + ε • (1 : S), Y⟫ + ⟪x, (A - A') Y⟫ ≤ 2 * ε := by
  have h : ⟪x, A Y - u • b⟫ ≤ ε := (inner_le_sum_abs_of_norm_le_one hx _).trans hr
  rw [inner_sub_right, real_inner_smul_right, real_inner_comm b x] at h
  rw [inner_add_left, ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left,
    show (A - A') Y = A Y - A' Y from rfl, inner_sub_right]
  linarith only [h, mul_le_mul_of_nonneg_left hb hu, congrArg (ε * ·) htr]

/-- Tang and Lim (2026), arXiv:2612.27844, equation (140). -/
theorem sdpDualMargin_product_le (ht : 0 ≤ t) (hx : ‖(t, x.ofLp)‖ ≤ 1)
    (htr : ⟪(1 : S), Y⟫ = 1) (hr : max ⟪c, Y⟫ 0 + ∑ i, |A Y i| ≤ ε) :
    ⟪t • c + A'.adjoint x + ε • (1 : S), Y⟫ + ⟪x, (A - A') Y⟫ ≤ 2 * ε := by
  rw [Prod.norm_def, Real.norm_of_nonneg ht, max_le_iff] at hx
  have hc := (mul_le_mul_of_nonneg_left (le_max_left ⟪c, Y⟫ 0) ht).trans
    (mul_le_of_le_one_left (le_max_right _ _) hx.1)
  rw [inner_add_left, inner_add_left, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left,
    real_inner_smul_left, htr, show (A - A') Y = A Y - A' Y from rfl, inner_sub_right]
  linarith only [hc, inner_le_sum_abs_of_norm_le_one hx.2 (A Y), hr]

private theorem norm_ofLp_le_sum_abs (v : E) : ‖v.ofLp‖ ≤ ∑ i, |v i| :=
  (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    Finset.single_le_sum (f := fun j => |v j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)

section OperatorNorm

variable [Nonempty ι]

private theorem neg_opNorm_mul_trace_le_inner (X : S) (hY : Y.toMatrix.PosSemidef) :
    -‖X.toMatrix‖ * ⟪(1 : S), Y⟫ ≤ ⟪X, Y⟫ := by
  have h : -‖X.toMatrix‖ ≤ X.minEigenvalue := by
    rw [SymmetricMatrix.minEigenvalue, Finset.le_inf'_iff]
    exact fun i _ => (abs_le.mp (spectrum.norm_le_norm_of_mem
      (X.isHermitian.eigenvalues_mem_spectrum_real i))).1
  exact (mul_le_mul_of_nonneg_right h ((norm_nonneg Y).trans
    (Y.norm_le_inner_one_of_posSemidef hY))).trans (X.minEigenvalue_mul_trace_le_inner Y hY)

theorem sum_abs_le_mul_trace_of_opNorm_sum_le {a : κ → S}
    (ha : ∑ i, ‖(a i).toMatrix‖ ≤ B) (hY : Y.toMatrix.PosSemidef) :
    ∑ i, |⟪a i, Y⟫| ≤ B * ⟪(1 : S), Y⟫ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha ((norm_nonneg Y).trans
    (Y.norm_le_inner_one_of_posSemidef hY)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => abs_le.mpr ⟨?_, ?_⟩
  · simpa only [neg_mul] using neg_opNorm_mul_trace_le_inner (a i) hY
  · simpa only [SymmetricMatrix.toMatrix_neg, norm_neg, inner_neg_left, neg_mul,
      neg_le_neg_iff] using neg_opNorm_mul_trace_le_inner (-a i) hY

end OperatorNorm

theorem sdpPrimalMargin_trace_lower_bound (hB : 1 ≤ B) (hε : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hY : Y.toMatrix.PosSemidef) (hu : 0 ≤ u)
    (htr : ⟪(1 : S), Y⟫ + u = 1) (hr : ∑ i, |A Y i - u * b i| ≤ ε) :
    1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫ := by
  have hB' : 0 < B := by linarith
  have hn := (norm_nonneg Y).trans (Y.norm_le_inner_one_of_posSemidef hY)
  have h : u * B⁻¹ ≤ B * ⟪(1 : S), Y⟫ + 1 / (2 * B) := calc
    u * B⁻¹ ≤ u * ‖b.ofLp‖ := mul_le_mul_of_nonneg_left hb hu
    _ = ‖(u • b).ofLp‖ := by rw [WithLp.ofLp_smul, norm_smul, Real.norm_of_nonneg hu]
    _ ≤ ‖(A Y).ofLp‖ + ‖(A Y - u • b).ofLp‖ := by
      rw [WithLp.ofLp_sub]
      exact norm_le_norm_add_norm_sub _ _
    _ ≤ _ := add_le_add ((norm_ofLp_le_sum_abs _).trans (hA Y hY))
      ((norm_ofLp_le_sum_abs _).trans (hr.trans hε))
  field_simp at h ⊢
  linarith only [h, htr, mul_le_mul_of_nonneg_right (one_le_pow₀ hB (n := 2)) hn]

theorem sdpDualMargin_norm_lower_bound [Nonempty ι] (hB : 1 ≤ B) (hε : ε ≤ 1 / (2 * B))
    (hA : ∀ Z : S, Z.toMatrix.PosSemidef → ∑ i, |A Z i| ≤ B * ⟪(1 : S), Z⟫)
    (hc : c.minEigenvalue ≤ -B⁻¹) (ht : 0 ≤ t) (hx : ‖(t, x.ofLp)‖ = 1)
    (hp : -ε ≤ (t • c + A.adjoint x).minEigenvalue) :
    1 / (2 * B ^ 2) ≤ ‖x.ofLp‖ := by
  have hB' : 0 < B := by linarith
  rw [Prod.norm_def, Real.norm_of_nonneg ht] at hx
  obtain h | h := max_eq_iff.mp hx
  · rw [h.1, one_smul] at hp
    obtain ⟨Y, hY, htr, _, he⟩ := c.exists_trace_minimizer
    have hl := (c + A.adjoint x).minEigenvalue_mul_trace_le_inner Y hY
    rw [htr, mul_one, inner_add_left, he, ContinuousLinearMap.adjoint_inner_left] at hl
    have hsum := hA Y hY
    rw [htr, mul_one] at hsum
    have hu := (inner_le_norm_mul_sum_abs x (A Y)).trans
      (mul_le_mul_of_nonneg_left hsum (norm_nonneg _))
    have hh : B⁻¹ ≤ 1 / (2 * B) + ‖x.ofLp‖ * B := by linarith only [hε, hp, hl, hu, hc]
    field_simp at hh ⊢
    linarith
  · rw [h.1]
    field_simp
    linarith [one_le_pow₀ hB (n := 2)]

theorem sdpMargin_normalized_witness (hB : 0 < B)
    (hμ : 1 / (2 * B ^ 2) ≤ ‖x.ofLp‖) (hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫)
    (hY : Y.toMatrix.PosSemidef) :
    ‖(‖x.ofLp‖⁻¹ • x).ofLp‖ = 1 ∧ (⟪(1 : S), Y⟫⁻¹ • Y).toMatrix.PosSemidef ∧
      ⟪(1 : S), ⟪(1 : S), Y⟫⁻¹ • Y⟫ = 1 := by
  have hx : 0 < ‖x.ofLp‖ := lt_of_lt_of_le (by positivity) hμ
  have hn : 0 < ⟪(1 : S), Y⟫ := lt_of_lt_of_le (by positivity) hν
  refine ⟨norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.mp hx), ?_, ?_⟩
  · rw [SymmetricMatrix.toMatrix_smul]
    exact hY.smul (by positivity)
  · rw [real_inner_smul_right, inv_mul_cancel₀ hn.ne']

private theorem normalized_product_bound {μ ν : ℝ} (hB : 0 < B) (hε : 0 ≤ ε)
    (hμ : 1 / (2 * B ^ 2) ≤ μ) (hν : 1 / (4 * B ^ 2) ≤ ν) :
    2 * ε / (μ * ν) ≤ 16 * B ^ 4 * ε := by
  have hm : 0 ≤ μ := le_trans (by positivity) hμ
  calc
    2 * ε / (μ * ν) ≤ 2 * ε / (1 / (2 * B ^ 2) * (1 / (4 * B ^ 2))) := by gcongr
    _ = _ := by field_simp; ring

theorem sdpMargin_normalized_cross_le (hB : 0 < B) (hε : 0 ≤ ε)
    (hμ : 1 / (2 * B ^ 2) ≤ ‖x.ofLp‖) (hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫)
    (hZ : Z.toMatrix.PosSemidef) (hY : Y.toMatrix.PosSemidef)
    (hp : ⟪Z, Y⟫ + ⟪x, (A - A') Y⟫ ≤ 2 * ε) :
    ⟪‖x.ofLp‖⁻¹ • x, (A - A') (⟪(1 : S), Y⟫⁻¹ • Y)⟫ ≤ 2 * ε / (‖x.ofLp‖ * ⟪(1 : S), Y⟫) ∧
      2 * ε / (‖x.ofLp‖ * ⟪(1 : S), Y⟫) ≤ 16 * B ^ 4 * ε := by
  refine ⟨?_, normalized_product_bound hB hε hμ hν⟩
  have h : 0 ≤ ⟪Z, Y⟫ := trace_mul_nonneg_of_posSemidef hZ hY
  have hν' := (norm_nonneg Y).trans (Y.norm_le_inner_one_of_posSemidef hY)
  rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    ← mul_inv, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left h).trans hp) (by positivity)

theorem sdpMargin_normalized_residual_le (hB : 0 < B) (hε : 0 ≤ ε)
    (hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫) (hr : ∑ i, |A Y i - u * b i| ≤ ε) :
    ∑ i, |A (⟪(1 : S), Y⟫⁻¹ • Y) i - (⟪(1 : S), Y⟫⁻¹ * u) * b i| ≤ 4 * B ^ 2 * ε := by
  have hn : 0 < ⟪(1 : S), Y⟫ := lt_of_lt_of_le (by positivity) hν
  have hu : ⟪(1 : S), Y⟫⁻¹ ≤ 4 * B ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hn, mul_comm]
    exact (div_le_iff₀ (by positivity)).mp hν
  rw [map_smul]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hn), ← Finset.mul_sum]
  rw [← mul_assoc 4]
  exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr hn.le)).trans
    (mul_le_mul_of_nonneg_right hu hε)

theorem sdpMargin_normalized_product_le [Nonempty ι] {M : S} {μ : ℝ}
    (hB : 16 ≤ B) (hε : 0 ≤ ε) (hε' : ε ≤ (B ^ 56)⁻¹)
    (hμ : 1 / (2 * B ^ 2) ≤ μ) (hν : 1 / (4 * B ^ 2) ≤ ⟪(1 : S), Y⟫)
    (hm : -ε ≤ M.minEigenvalue) (hp : ⟪M + ε • (1 : S), Y⟫ ≤ 2 * ε) :
    let ν := ⟪(1 : S), Y⟫
    let δ := (B ^ 48)⁻¹
    let Z := μ⁻¹ • M + δ • (1 : S)
    ε / μ < δ ∧ Z.toMatrix.PosDef ∧ ⟪Z, ν⁻¹ • Y⟫ ≤ 2 * ε / (μ * ν) + δ ∧
      2 * ε / (μ * ν) + δ ≤ 2 * δ := by
  have hB₁ : 1 ≤ B := by linarith
  have hB₀ : 0 < B := by linarith
  have hμ' : 0 < μ := lt_of_lt_of_le (by positivity) hμ
  have hν' : 0 < ⟪(1 : S), Y⟫ := lt_of_lt_of_le (by positivity) hν
  have hd : ε / μ < (B ^ 48)⁻¹ := by
    refine (div_le_div₀ (by positivity) hε' (by positivity) hμ).trans_lt ?_
    field_simp
    exact lt_of_lt_of_le (by linarith : 2 < B) (le_self_pow₀ hB₁ (by decide))
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [← SymmetricMatrix.minEigenvalue_pos_iff, SymmetricMatrix.minEigenvalue_add_smul_one]
    have hl := (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hμ'.le)).trans
      (M.mul_le_minEigenvalue_smul (inv_nonneg.mpr hμ'.le))
    rw [div_eq_inv_mul] at hd
    linarith only [hl, hd]
  · rw [inner_add_left, real_inner_smul_left] at hp
    have hu : ⟪M, Y⟫ ≤ 2 * ε := (le_add_of_nonneg_right (mul_nonneg hε hν'.le)).trans hp
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_right, inv_mul_cancel₀ hν'.ne', mul_one, ← mul_assoc, ← mul_inv,
      div_eq_inv_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hu (by positivity)) _
  · have hu : 16 * B ^ 4 * ε ≤ (B ^ 48)⁻¹ := by
      refine (mul_le_mul_of_nonneg_left hε' (by positivity)).trans ?_
      field_simp
      exact hB.trans (le_self_pow₀ hB₁ (by decide))
    rw [two_mul (B ^ 48)⁻¹]
    exact add_le_add_left ((normalized_product_bound hB₀ hε hμ hν).trans hu) _

end Optimlib
