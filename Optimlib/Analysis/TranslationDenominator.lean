module

public import Optimlib.Analysis.TranslationProjection
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

/-- Tang and Lim, arXiv:2612.27844, (25). -/
def Close {ι : Type*} [Fintype ι] (H : ℝ) (E : Submodule ℝ (ι → ℝ))
    (a : EuclideanSpace ℝ ι) (q : ℕ) : Prop :=
  ∃ z : ι → ℤ, ‖(q : ℝ) • a - residual E (WithLp.toLp 2 fun i => (z i : ℝ))‖ ≤ (H ^ 25)⁻¹

private theorem norm_le_dim_mul {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) {r : ℝ}
    (h : ∀ i, |v i| < r) : ‖v‖ ≤ m * r := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  calc
    ‖v‖ = ‖∑ i, b.repr v i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ _ : Fin m, r := norm_sum_le_of_le _ fun i _ => by
      rw [norm_smul, b.norm_eq_one, mul_one, Real.norm_eq_abs]
      exact (h i).le
    _ = _ := by simp

private theorem exists_close {m : ℕ} {H : ℝ} (hH : 2 + (m : ℝ) ≤ H)
    (E : Submodule ℝ (Fin m → ℝ)) (e x : EuclideanSpace ℝ (Fin m)) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ H ^ (26 * m) ∧ Close H E (normal E e x) q := by
  let n := ⌊H ^ 26⌋₊
  have hH₁ : 1 ≤ H := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hn : 0 < n := Nat.floor_pos.mpr (one_le_pow₀ hH₁)
  have hp : 1 ≤ H ^ 25 := one_le_pow₀ hH₁
  have hm : (m : ℝ) * H ^ 25 ≤ n := by
    refine le_trans ?_ (Nat.sub_one_lt_floor (H ^ 26)).le
    linarith only [hp, mul_le_mul_of_nonneg_right hH (zero_le_one.trans hp)]
  obtain ⟨z, q, hq, hqn, hz⟩ := Real.exists_pi_nat_abs_mul_sub_lt (normal E e x).ofLp hn
  refine ⟨q, hq, ?_, z, ?_⟩
  · refine (Nat.cast_le.mpr hqn).trans ?_
    rw [Nat.cast_pow, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (zero_le_one.trans (one_le_pow₀ hH₁))) m
  · let V := (E.map (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearMap)ᗮ
    let w : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i => (z i : ℝ)
    have hv : (q : ℝ) • normal E e x ∈ V :=
      V.smul_mem _ (V.smul_mem _ (V.starProjection_apply_mem x))
    have h := V.norm_starProjection_apply_le ((q : ℝ) • normal E e x - w)
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hv] at h
    refine h.trans ((norm_le_dim_mul ((q : ℝ) • normal E e x - w) hz).trans ?_)
    rw [mul_one_div, ← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr hn) (zero_lt_one.trans_le hp),
      one_mul]
    exact hm

/-- Tang and Lim, arXiv:2612.27844, (25). -/
theorem exists_denominator {m : ℕ} {κ : Type*} [Fintype κ] {H : ℝ} (hH : 2 + (m : ℝ) ≤ H)
    (E : Submodule ℝ (Fin m → ℝ)) (F : Submodule ℝ (κ → ℝ))
    (e x : EuclideanSpace ℝ (Fin m)) (f y : EuclideanSpace ℝ κ) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ H ^ (26 * m) ∧
      (Close H E (normal E e x) q ∨ Close H F (normal F f y) q) ∧
      ∀ t : ℕ, 1 ≤ t → t < q → ¬ Close H E (normal E e x) t ∧ ¬ Close H F (normal F f y) t := by
  classical
  obtain ⟨q, hq, hqH, h⟩ := exists_close hH E e x
  have hex : ∃ t : ℕ, 1 ≤ t ∧ (Close H E (normal E e x) t ∨ Close H F (normal F f y) t) :=
    ⟨q, hq, Or.inl h⟩
  obtain ⟨ht, hc⟩ := Nat.find_spec hex
  have hle : Nat.find hex ≤ q := Nat.find_min' hex ⟨hq, Or.inl h⟩
  refine ⟨Nat.find hex, ht, (Nat.cast_le.mpr hle).trans hqH, hc, fun t ht hlt => ?_⟩
  exact not_or.mp fun h => Nat.find_min hex hlt ⟨ht, h⟩

end Optimlib.TranslationCount
