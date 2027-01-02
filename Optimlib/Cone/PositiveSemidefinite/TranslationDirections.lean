module

public import Optimlib.Cone.PositiveSemidefinite.TranslationGeometry

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

open PenalizedMinimizer
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)} {p n : ℕ} {H : ℝ}

local notation "X" => EuclideanSpace ℝ ι

private theorem Direction.neg {b : ℝ} {e : X} (he : Direction E b e) : Direction E b (-e) := by
  refine ⟨fun i => ?_, (norm_neg e).le.trans he.2.1, fun z hz => ?_⟩
  · obtain ⟨k, hk⟩ := he.1 i
    exact ⟨-k, by rw [PiLp.neg_apply, hk, Int.cast_neg]⟩
  · rw [inner_neg_left, he.2.2 z hz, neg_zero]

private theorem exists_rounded_axis {R b s : ℝ} (hs : 0 ≤ s) (hb : s + R ≤ b)
    (hcover : ∀ x : X, residual E x = x → ∃ y : X, Direction E ‖y‖ y ∧ ‖x - y‖ ≤ R)
    (u : X) (hu : ‖u‖ = 1) :
    ∃ e : X, Direction E b e ∧ ∀ x : X,
      s * |⟪u, residual E x⟫| - R * ‖residual E x‖ ≤ |⟪e, x⟫| := by
  let v := residual E (s • u)
  obtain ⟨e, he, hclose⟩ := hcover v
    (Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _))
  have hv : ‖v‖ ≤ s := by
    calc
      ‖v‖ ≤ ‖s • u‖ := Submodule.norm_starProjection_apply_le _ _
      _ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs, hu, mul_one]
  refine ⟨e, ⟨he.1, (norm_le_norm_add_norm_sub v e).trans ((add_le_add hv hclose).trans hb),
    he.2.2⟩, ?_⟩
  intro x
  have hx := he.2.2 _ (sub_residual_mem E x)
  rw [inner_sub_right, sub_eq_zero] at hx
  have hvx : ⟪s • u - v, residual E x⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero _ _ (Submodule.starProjection_apply_mem _ _)
  rw [inner_sub_left, real_inner_smul_left, sub_eq_zero] at hvx
  have herr := (abs_real_inner_le_norm (v - e) (residual E x)).trans
    (mul_le_mul_of_nonneg_right hclose (norm_nonneg _))
  rw [inner_sub_left, ← hvx, ← hx] at herr
  have h := (abs_sub_abs_le_abs_sub _ _).trans herr
  rw [abs_mul, abs_of_nonneg hs] at h
  exact sub_le_comm.mp h

/-- Tang and Lim, arXiv:2612.27844, Appendix C.1, (23). -/
theorem exists_directions
    (hn : 2 ≤ n) (hp : 1 ≤ p) (hι : Fintype.card ι = p) (hd : p ≤ n ^ 2) (hH : 1 ≤ H)
    (hcover : ∀ x : X, residual E x = x →
      ∃ y : X, Direction E ‖y‖ y ∧ ‖x - y‖ ≤ (n : ℝ) ^ 4 * H ^ 3) :
    ∃ e : Fin (2 * p) → X, (∀ i, Direction E ((n : ℝ) ^ 10 * H ^ 3) (e i)) ∧
      ∀ x : X, ∃ i, distance x E ≤ ⟪e i, x⟫ := by
  let R := (n : ℝ) ^ 4 * H ^ 3
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hR : 1 ≤ R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_two.trans hn'))
    (one_le_pow₀ hH)
  have hb : (R + 1) * n + R ≤ (n : ℝ) ^ 10 * H ^ 3 := by
    calc
      _ ≤ 3 * n * R := by nlinarith only [hn', hR]
      _ ≤ (n : ℝ) ^ 5 * n * R := by
        gcongr
        exact_mod_cast (show 3 ≤ 2 ^ 5 by decide).trans (Nat.pow_le_pow_left hn 5)
      _ = _ := by dsimp [R]; ring
  let u := EuclideanSpace.basisFun ι ℝ
  choose e he he' using fun i => exists_rounded_axis (by positivity) hb hcover (u i)
    (u.norm_eq_one i)
  let σ : Fin (2 * p) ≃ ι ⊕ ι := Fintype.equivOfCardEq (by simp [hι, two_mul])
  refine ⟨fun k => Sum.elim e (-e) (σ k), ?_, ?_⟩ <;> dsimp only
  · intro k
    cases σ k with
    | inl i => exact he i
    | inr i => exact (he i).neg
  intro x
  have : Nonempty ι := Fintype.card_pos_iff.mp (by rw [hι]; exact hp)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => ‖⟪u i, residual E x⟫‖)
  have hx := u.norm_le_card_mul_iSup_norm_inner (residual E x)
  rw [← hi, Real.norm_eq_abs, hι] at hx
  have hd' : Real.sqrt p ≤ n := Real.sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hd⟩
  have h : distance x E ≤ |⟪e i, x⟫| := by
    rw [← norm_residual]
    refine le_trans ?_ (he' i x)
    rw [le_sub_iff_add_le', ← add_one_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hx.trans (mul_le_mul_of_nonneg_right hd' (abs_nonneg _))) (by positivity)
  rcases le_abs.mp h with h | h
  · exact ⟨σ.symm (.inl i), by rw [Equiv.apply_symm_apply]; exact h⟩
  · exact ⟨σ.symm (.inr i), by
      rw [Equiv.apply_symm_apply, Sum.elim_inr, Pi.neg_apply, inner_neg_left]
      exact h⟩

end Optimlib.TranslationCount
