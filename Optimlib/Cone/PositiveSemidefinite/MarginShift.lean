module

public import Optimlib.Cone.PositiveSemidefinite.Feasibility

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ]

local notation "S" => SymmetricMatrix ι
local notation "E" => EuclideanSpace ℝ κ

variable {A : SymmetricMatrix ι →L[ℝ] EuclideanSpace ℝ κ} {b : EuclideanSpace ℝ κ}
  {c : SymmetricMatrix ι} {ε : ℝ}

private theorem primal_lower [Nonempty κ] (hε : 0 ≤ ε) (x : E) (hx : ‖x.ofLp‖ ≤ 2)
    (hp : 2 * ε < (A.adjoint x).minEigenvalue) (hb : ⟪b, x⟫ < -(2 * ε)) :
    ε < sdpPrimalMargin A b := by
  have hn : x.ofLp ≠ 0 := by
    rw [Ne, WithLp.ofLp_eq_zero]
    rintro rfl
    simp at hb
    linarith
  have hr := norm_pos_iff.mpr hn
  refine lt_of_lt_of_le ?_ ((isGreatest_sdpPrimalMargin A b).2
    (Set.mem_image_of_mem _ (show ‖x.ofLp‖⁻¹ • x ∈ {y : E | ‖y.ofLp‖ = 1} from
      norm_smul_inv_norm (𝕜 := ℝ) hn)))
  rw [lt_min_iff, map_smul, real_inner_smul_right, ← mul_neg]
  have h := mul_le_mul_of_nonneg_right hx hε
  exact ⟨lt_of_lt_of_le ((lt_inv_mul_iff₀ hr).mpr (h.trans_lt hp))
    (SymmetricMatrix.mul_le_minEigenvalue_smul _ (by positivity)),
    (lt_inv_mul_iff₀ hr).mpr (by linarith)⟩

theorem exists_shift_of_abs_sdpPrimalMargin_le [Nonempty κ] (hε : ε < 1 / 6)
    (h : |sdpPrimalMargin A b| ≤ ε) :
    ∃ i : κ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ (A' : S →L[ℝ] E) (t : ℝ), (∀ x : E, A'.adjoint x = A.adjoint x + (x i * t) • 1) →
      1 ≤ σ * t → (∃ z : E, ‖z.ofLp‖ ≤ 1 ∧ ⟪b, z⟫ < -(3 * ε) ∧
        -(1 / 2) ≤ (A'.adjoint z).minEigenvalue) → ε < sdpPrimalMargin A' b := by
  obtain ⟨x, hx, he⟩ := (isGreatest_sdpPrimalMargin A b).1
  change ‖x.ofLp‖ = 1 at hx
  have hi : ∃ i, |x i| = 1 := by
    by_contra! hn
    refine hx.not_lt ((pi_norm_lt_iff zero_lt_one).mpr fun i => ?_)
    exact lt_of_le_of_ne ((norm_le_pi_norm x.ofLp i).trans_eq hx) (hn i)
  obtain ⟨i, hi⟩ := hi
  refine ⟨i, x i, (abs_eq zero_le_one).mp hi, ?_⟩
  rintro A' t ht hs ⟨z, hz, hb, hp⟩
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp ((abs_le.mp h).1.trans_eq he.symm)
  refine primal_lower ((abs_nonneg _).trans h) (x + z) ?_ ?_ ?_
  · rw [WithLp.ofLp_add]
    exact (norm_add_le _ _).trans (by linarith)
  · rw [map_add]
    apply lt_of_lt_of_le _ (SymmetricMatrix.add_le_minEigenvalue_add _ _)
    rw [ht x, SymmetricMatrix.minEigenvalue_add_smul_one]
    linarith
  · rw [inner_add_right]
    linarith

private theorem dual_coordinate (hε : ε < 1 / 2) (h₀ : 0 ≤ ε) {s : ℝ} {x : E}
    (hs : 0 ≤ s) (hx : ‖(s, x.ofLp)‖ = 1)
    (hp : -ε ≤ (s • c + A.adjoint x).minEigenvalue) (Y : S) (hY : Y.toMatrix.PosSemidef)
    (hc : ⟪c, Y⟫ + ε * ⟪(1 : S), Y⟫ + 2 * ε * ∑ i, |A Y i| < 0) :
    ∃ i, 2 * ε < |x i| := by
  by_contra! h
  have hn : ‖x.ofLp‖ ≤ 2 * ε := (pi_norm_le_iff_of_nonneg (by positivity)).mpr h
  rw [Prod.norm_def, Real.norm_of_nonneg hs] at hx
  have he : s = 1 := by
    rcases max_eq_iff.mp hx with h | h
    · exact h.1
    · linarith [h.1]
  subst s
  rw [one_smul, SymmetricMatrix.le_minEigenvalue_iff] at hp
  have hi := (mem_positiveSemidefiniteCone_iff_inner_nonneg ι _).mp hp Y hY
  rw [inner_sub_left, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left] at hi
  have hu : ⟪x, A Y⟫ ≤ 2 * ε * ∑ i, |A Y i| := by
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.inner_apply]
    exact (le_abs_self _).trans ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)))
  linarith

theorem exists_shift_of_abs_sdpDualMargin_le (hε : ε < 1 / 2) (h : |sdpDualMargin A c| ≤ ε)
    (hneg : ∃ Y : S, Y.toMatrix.PosSemidef ∧
      ⟪c, Y⟫ + ε * ⟪(1 : S), Y⟫ + 2 * ε * ∑ i, |A Y i| < 0) :
    ∃ i : κ, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ (A' : S →L[ℝ] E) (t : ℝ), (∀ x : E, A'.adjoint x = A.adjoint x + (x i * t) • 1) →
      1 ≤ σ * t → ε < sdpDualMargin A' c := by
  obtain ⟨Y, hY, hc⟩ := hneg
  obtain ⟨⟨s, x⟩, ⟨hs, hx⟩, he⟩ := (isGreatest_sdpDualMargin A c).1
  have hp : -ε ≤ (s • c + A.adjoint x).minEigenvalue := (abs_le.mp h).1.trans_eq he.symm
  have h₀ := (abs_nonneg _).trans h
  obtain ⟨i, hi⟩ := dual_coordinate hε h₀ hs hx hp Y hY hc
  obtain ⟨σ, hσ, hxi⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ x i = |x i| * σ := by
    rcases le_total 0 (x i) with hn | hn
    · exact ⟨1, .inl rfl, by simp [abs_of_nonneg hn]⟩
    · exact ⟨-1, .inr rfl, by simp [abs_of_nonpos hn]⟩
  refine ⟨i, σ, hσ, fun A' t ht hst => ?_⟩
  refine lt_of_lt_of_le ?_ ((isGreatest_sdpDualMargin A' c).2
    (Set.mem_image_of_mem _ (x := (s, x)) ⟨hs, hx⟩))
  change ε < (s • c + A'.adjoint x).minEigenvalue
  rw [ht, ← add_assoc, SymmetricMatrix.minEigenvalue_add_smul_one, hxi, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left hst (abs_nonneg (x i))]

end Optimlib
