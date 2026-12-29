module

public import Optimlib.Algorithm.SVRG

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators NNReal RealInnerProductSpace

namespace Optimlib

noncomputable def svrgEpochCount (ρ C ε : ℝ) : ℕ := ⌈Real.log (ε / C) / Real.log ρ⌉₊

namespace FiniteSumModel

variable {ι H : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {f : ι → H → ℝ} {L : ℝ≥0} {μ η ε : ℝ}
  {p : H} {m K : ℕ} (h : FiniteSumModel f L μ p)

include h

theorem svrgStep_le (hη : 0 ≤ η) (s x : H) :
    (𝔼 i, ‖svrgStep f η s x i - p‖ ^ 2) ≤ ‖x - p‖ ^ 2 -
      2 * η * (1 - 2 * (L : ℝ) * η) * finiteSumError f p x +
      4 * (L : ℝ) * η ^ 2 * finiteSumError f p s := by
  have hm := h.expect_controlVariate_sq_le x (componentGradients f s)
  have hv : (𝔼 i, ‖controlVariate f x (componentGradients f s) i‖ ^ 2) ≤
      4 * (L : ℝ) * (finiteSumError f p x + finiteSumError f p s) := by
    apply hm.trans
    change 2 * gradientError f p x + 2 * gradientError f p s ≤ _
    linarith only [h.gradientError_le x, h.gradientError_le s]
  have hl : finiteSumError f p x ≤ ⟪gradient (uniformObjective f) x, x - p⟫ :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos h.mu_pos).le (sq_nonneg _))).trans
      (h.inner_lower x)
  simp only [svrgStep, sub_right_comm x _ p, norm_sub_sq_real (x - p),
    real_inner_comm _ (x - p), real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, expect_add_distrib, expect_sub_distrib, Fintype.expect_const, ← mul_expect,
    ← uniformMean_inner, h.mean_controlVariate]
  linarith only [mul_le_mul_of_nonneg_left hl hη, mul_le_mul_of_nonneg_left hv (sq_nonneg η)]

theorem svrgInner_conditional (hη : 0 ≤ η) (s : H) (j : Fin m) (ω : Fin m → ι) :
    resampleMean j (fun ξ => ‖svrgInner f η s ξ (j.val + 1) - p‖ ^ 2) ω ≤
      ‖svrgInner f η s ω j.val - p‖ ^ 2 -
      2 * η * (1 - 2 * (L : ℝ) * η) * finiteSumError f p (svrgInner f η s ω j.val) +
      4 * (L : ℝ) * η ^ 2 * finiteSumError f p s := by
  have hx := svrgInner_adapted f η s j.isLt.le
  simp only [resampleMean_real, svrgInner_succ, Function.update_self, hx.update]
  exact h.svrgStep_le hη s _

private theorem svrgInner_sum_le (hη : 0 ≤ η) (s : H) (m : ℕ) :
    2 * η * (1 - 2 * (L : ℝ) * η) *
        (∑ j ∈ range m, 𝔼 ω : Fin m → ι, finiteSumError f p (svrgInner f η s ω j)) ≤
      ‖s - p‖ ^ 2 + m * (4 * (L : ℝ) * η ^ 2 * finiteSumError f p s) := by
  let d (j : ℕ) := 𝔼 ω : Fin m → ι, ‖svrgInner f η s ω j - p‖ ^ 2
  let e (j : ℕ) := 𝔼 ω : Fin m → ι, finiteSumError f p (svrgInner f η s ω j)
  have ht := sum_range_le_of_telescope (k := m) (v := d)
    (e := fun j => 2 * η * (1 - 2 * (L : ℝ) * η) * e j -
      4 * (L : ℝ) * η ^ 2 * finiteSumError f p s) (by
        intro j hj
        have hs := expect_le_expect (s := univ) fun ω _ => h.svrgInner_conditional hη s ⟨j, hj⟩ ω
        rw [expect_resampleMean, expect_add_distrib, expect_sub_distrib, ← mul_expect,
          Fintype.expect_const] at hs
        unfold e d
        linarith only [hs])
  have h0 : d 0 = ‖s - p‖ ^ 2 := by simp only [d, svrgInner_zero, Fintype.expect_const]
  have hn : 0 ≤ d m := expect_nonneg fun _ _ => sq_nonneg _
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, h0] at ht
  exact sub_le_iff_le_add.mp (ht.trans (sub_le_self _ hn))

private theorem svrgSnapshot_jensen (η : ℝ) (s : H) (hm : 0 < m) (ω : Fin m → ι) :
    m * finiteSumError f p (svrgSnapshot f η s ω) ≤
      ∑ j ∈ range m, finiteSumError f p (svrgInner f η s ω j) := by
  have hn : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [svrgSnapshot_eq]
  unfold finiteSumError
  rw [mul_sub, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  refine sub_le_sub ?_ le_rfl
  rw [← le_inv_mul_iff₀ hn]
  simpa only [← Finset.smul_sum, smul_eq_mul, mul_sum] using
    h.objective_convex.map_sum_le (t := range m) (p := svrgInner f η s ω)
      (w := fun _ => (m : ℝ)⁻¹) (fun _ _ => by positivity) (by simp [nsmul_eq_mul, hn.ne'])
      (fun _ _ => Set.mem_univ _)

theorem svrgSnapshot_le (hη : 0 < η) (hstep : 2 * (L : ℝ) * η < 1) (hm : 0 < m)
    (s : H) : (𝔼 ω : Fin m → ι, finiteSumError f p (svrgSnapshot f η s ω)) ≤
      svrgRate L μ η m * finiteSumError f p s := by
  have hj := expect_le_expect (s := univ) fun ω _ => h.svrgSnapshot_jensen η s hm ω
  rw [← mul_expect, expect_sum_comm] at hj
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have ht := sub_pos.mpr hstep
  have hμ := h.mu_pos
  have hsum := (mul_le_mul_of_nonneg_left hj
    (show 0 ≤ 2 * η * (1 - 2 * (L : ℝ) * η) by positivity)).trans (h.svrgInner_sum_le hη.le s m)
  apply le_of_mul_le_mul_left _ (show 0 < 2 * η * (1 - 2 * (L : ℝ) * η) * m by positivity)
  rw [mul_assoc (2 * η * (1 - 2 * (L : ℝ) * η))]
  refine hsum.trans ?_
  have hd : ‖s - p‖ ^ 2 ≤ 2 / μ * finiteSumError f p s := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith only [h.growth s]
  refine (add_le_add hd le_rfl).trans_eq ?_
  unfold svrgRate
  field_simp
  ring

theorem svrgOrbit_conditional (hη : 0 < η) (hstep : 2 * (L : ℝ) * η < 1) (hm : 0 < m)
    (s : H) (k : Fin K) (ω : Fin K → Fin m → ι) :
    resampleMean k (fun ξ => finiteSumError f p (svrgOrbit f η s ξ (k.val + 1))) ω ≤
      svrgRate L μ η m * finiteSumError f p (svrgOrbit f η s ω k.val) := by
  have hs := svrgOrbit_adapted (m := m) f η s k.isLt.le
  simp only [resampleMean_real, svrgOrbit_succ, Function.update_self, hs.update]
  exact h.svrgSnapshot_le hη hstep hm _

theorem svrgOrbit_le (hη : 0 < η) (hstep : 2 * (L : ℝ) * η < 1) (hm : 0 < m) (s : H)
    {k : ℕ} (hk : k ≤ K) :
    (𝔼 ω : Fin K → Fin m → ι, finiteSumError f p (svrgOrbit f η s ω k)) ≤
      svrgRate L μ η m ^ k * finiteSumError f p s := by
  induction k with
  | zero => simp only [svrgOrbit_zero, Fintype.expect_const, pow_zero, one_mul, le_refl]
  | succ k ih =>
    have hs := expect_le_expect (s := univ) fun ω _ => h.svrgOrbit_conditional hη hstep hm s
      (⟨k, hk⟩ : Fin K) ω
    rw [expect_resampleMean, ← mul_expect] at hs
    rw [pow_succ', mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hk))
      (svrgRate_pos h.L_pos h.mu_pos hη hstep hm).le)

theorem svrgOrbit_le_two_thirds (hm : 32 * (L : ℝ) / μ ≤ m) (s : H) (K : ℕ) :
    (𝔼 ω : Fin K → Fin m → ι,
      finiteSumError f p (svrgOrbit f (1 / (8 * (L : ℝ))) s ω K)) ≤
      (2 / 3 : ℝ) ^ K * finiteSumError f p s := by
  have hL := h.L_pos
  have hμ := h.mu_pos
  have hm' : 0 < m := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hm)
  have hη : 0 < 1 / (8 * (L : ℝ)) := by positivity
  have hstep : 2 * (L : ℝ) * (1 / (8 * (L : ℝ))) < 1 := by field_simp; norm_num
  refine (h.svrgOrbit_le hη hstep hm' s le_rfl).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (svrgRate_pos hL hμ hη hstep hm').le
    (svrgRate_le_two_thirds hL hμ hm) K) (h.error_nonneg s)

theorem svrgOrbit_le_epsilon (hη : 0 < η) (hstep : 2 * (L : ℝ) * η < 1) (hm : 0 < m)
    (hρ : svrgRate L μ η m < 1) (s : H) (hε : 0 < ε)
    (hK : svrgEpochCount (svrgRate L μ η m) (finiteSumError f p s) ε ≤ K) :
    (𝔼 ω : Fin K → Fin m → ι, finiteSumError f p (svrgOrbit f η s ω K)) ≤ ε := by
  have hb := h.svrgOrbit_le hη hstep hm s (le_refl K)
  rcases (h.error_nonneg s).eq_or_lt with hz | hp
  · exact hb.trans (by rw [← hz, mul_zero]; exact hε.le)
  exact le_epsilon_of_le_geometric (svrgRate_pos h.L_pos h.mu_pos hη hstep hm) hρ hp hε hb
    (Nat.ceil_le.mp hK)

theorem svrgComplexity (hη : 0 < η) (hstep : 2 * (L : ℝ) * η < 1) (hm : 0 < m)
    (hρ : svrgRate L μ η m < 1) (s : H) (hε : 0 < ε) :
    let K := svrgEpochCount (svrgRate L μ η m) (finiteSumError f p s) ε
    (𝔼 ω : Fin K → Fin m → ι, finiteSumError f p (svrgCountedRun f η s ω K).1) ≤ ε ∧
    ∀ ω : Fin K → Fin m → ι, (svrgCountedRun f η s ω K).2 ≤ K * (Fintype.card ι + 2 * m) := by
  intro K
  simp only [svrgCountedRun_eq _ _ _ _ (le_refl K), le_refl, implies_true, and_true]
  exact h.svrgOrbit_le_epsilon hη hstep hm hρ s hε le_rfl

end FiniteSumModel

end Optimlib
