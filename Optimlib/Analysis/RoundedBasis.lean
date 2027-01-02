module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Module Finset

/-- Tang and Lim, arXiv:2612.27844, Lemma 10, (91a). -/
theorem exists_rounded_basis {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {d : ℕ} {r b : ℝ} (hd : finrank ℝ V = d)
    (hr : 0 ≤ r) (hb : 1 + (d + 1 : ℝ) * r ≤ b)
    (P : V → Prop) (hc : ∀ x, ∃ y, P y ∧ ‖x - y‖ ≤ r) :
    ∃ y : Fin d → V, (∀ i, P (y i) ∧ ‖y i‖ ≤ b) ∧
      (∀ z : EuclideanSpace ℝ (Fin d), ‖z‖ ≤ ‖∑ i, z i • y i‖) ∧
      Submodule.span ℝ (Set.range y) = ⊤ := by
  let u := (stdOrthonormalBasis ℝ V).reindex (finCongr hd)
  let a := 1 + (d : ℝ) * r
  have ha : 0 ≤ a := by unfold a; positivity
  choose y hy he using fun i => hc (a • u i)
  have hz (z : EuclideanSpace ℝ (Fin d)) : ‖z‖ ≤ ‖∑ i, z i • y i‖ := by
    have h₁ : ‖∑ i, z i • (a • u i)‖ = a * ‖z‖ := by
      simp_rw [smul_comm (z _ : ℝ) a, ← smul_sum, u.sum_repr_symm]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, LinearIsometryEquiv.norm_map]
    have h₂ : ‖∑ i, z i • (a • u i) - ∑ i, z i • y i‖ ≤ (d : ℝ) * (‖z‖ * r) := by
      rw [← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (‖z‖ * r) ?_).trans_eq (by simp))
      intro i _
      rw [← smul_sub, norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le z i) (he i) (norm_nonneg _) (norm_nonneg _)
    have h₃ := norm_le_norm_add_norm_sub (∑ i, z i • y i) (∑ i, z i • (a • u i))
    rw [h₁, norm_sub_rev] at h₃
    unfold a at h₃
    linarith only [h₃, h₂]
  refine ⟨y, fun i => ⟨hy i, ?_⟩, hz, Submodule.eq_top_of_finrank_eq ?_⟩
  · have h := norm_le_norm_add_norm_sub (a • u i) (y i)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha, u.norm_eq_one, mul_one] at h
    exact h.trans ((add_le_add le_rfl (he i)).trans (by unfold a; linarith only [hb]))
  have hi : LinearIndependent ℝ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro c h i
    have h₀ := hz (WithLp.toLp 2 c)
    rw [WithLp.ofLp_toLp, h, norm_zero] at h₀
    exact congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) (norm_le_zero_iff.mp h₀)
  rw [finrank_span_eq_card hi, Fintype.card_fin, hd]

end Optimlib
