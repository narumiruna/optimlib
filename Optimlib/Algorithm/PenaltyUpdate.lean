/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Smoothing and penalty parameter updates

Equation (19) of Nguyen et al. (2025), Algorithm 1, uses a scalar test `β k`.
We study infinite update sequences independently of the stopping test and the equation
solver. If the test eventually stays at or below the threshold, smoothing decays
geometrically and the penalty is constant on a tail. Otherwise the penalty tends to
infinity, but smoothing resets to its initial value infinitely often. Thus the rule
cannot give both parameter limits along the whole sequence.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib

/-- Above the threshold, reset smoothing and increase the penalty. At or below the
threshold, reduce smoothing and keep the penalty unchanged. -/
noncomputable def penaltyUpdate (μ₀ c₁ c₂ τ β μ α : ℝ) : ℝ × ℝ :=
  if τ < β then (μ₀, c₁ * α) else (c₂ * μ, α)

/-- The test at index `k` selects the parameters at index `k + 1`. -/
def IsPenaltyUpdate (μ α β : ℕ → ℝ) (c₁ c₂ τ : ℝ) : Prop :=
  ∀ k, (μ (k + 1), α (k + 1)) = penaltyUpdate (μ 0) c₁ c₂ τ (β k) (μ k) (α k)

namespace IsPenaltyUpdate

variable {μ α β : ℕ → ℝ} {c₁ c₂ τ : ℝ} {k : ℕ}

/-- A strict threshold violation selects the reset branch. -/
theorem step_of_lt (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hk : τ < β k) :
    μ (k + 1) = μ 0 ∧ α (k + 1) = c₁ * α k :=
  Prod.mk.inj (by simpa only [penaltyUpdate, ite_eq_left hk] using h k)

/-- Equality at the threshold selects the reduction branch. -/
theorem step_of_le (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hk : β k ≤ τ) :
    μ (k + 1) = c₂ * μ k ∧ α (k + 1) = α k :=
  Prod.mk.inj (by simpa only [penaltyUpdate, ite_eq_right hk.not_gt] using h k)

/-- Both branches preserve positive smoothing. -/
theorem mu_pos (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hμ : 0 < μ 0) (hc₂ : 0 < c₂)
    (k : ℕ) : 0 < μ k := by
  induction k with
  | zero => exact hμ
  | succ k ih =>
    rcases lt_or_ge τ (β k) with hk | hk
    · rw [(h.step_of_lt hk).1]
      exact hμ
    · rw [(h.step_of_le hk).1]
      exact mul_pos hc₂ ih

/-- Both branches preserve a positive penalty. -/
theorem alpha_pos (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hα : 0 < α 0) (hc₁ : 1 < c₁)
    (k : ℕ) : 0 < α k := by
  induction k with
  | zero => exact hα
  | succ k ih =>
    rcases lt_or_ge τ (β k) with hk | hk
    · rw [(h.step_of_lt hk).2]
      exact mul_pos (zero_lt_one.trans hc₁) ih
    · rw [(h.step_of_le hk).2]
      exact ih

/-- The penalty increases strictly at a reset. -/
theorem alpha_lt_succ (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hα : 0 < α 0) (hc₁ : 1 < c₁)
    (hk : τ < β k) : α k < α (k + 1) := by
  rw [(h.step_of_lt hk).2]
  exact lt_mul_of_one_lt_left (h.alpha_pos hα hc₁ k) hc₁

/-- In particular `α 0` is a lower bound for every penalty. -/
theorem monotone_alpha (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hα : 0 < α 0) (hc₁ : 1 < c₁) :
    Monotone α := by
  apply monotone_nat_of_le_succ
  intro k
  rcases lt_or_ge τ (β k) with hk | hk
  · exact (h.alpha_lt_succ hα hc₁ hk).le
  · exact (h.step_of_le hk).2.ge

/-- The exact parameter values on a tail with no more resets. -/
theorem tail_of_le (h : IsPenaltyUpdate μ α β c₁ c₂ τ) {N : ℕ}
    (hβ : ∀ k ≥ N, β k ≤ τ) (n : ℕ) :
    μ (n + N) = c₂ ^ n * μ N ∧ α (n + N) = α N := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hm, ha⟩ := h.step_of_le (hβ (n + N) (Nat.le_add_left _ _))
    rw [Nat.succ_add, hm, ha, ih.1, ih.2, pow_succ', mul_assoc]
    exact ⟨rfl, rfl⟩

/-- Finitely many threshold violations leave the penalty eventually constant. -/
theorem eventually_constant_alpha (h : IsPenaltyUpdate μ α β c₁ c₂ τ)
    (hβ : ∀ᶠ k in atTop, β k ≤ τ) : ∃ N, ∀ k ≥ N, α k = α N := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hβ
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (h.tail_of_le hN n).2

/-- Positive initial smoothing rules out arbitrarily late resets if smoothing tends to zero. -/
theorem eventually_le_of_tendsto_mu_zero (h : IsPenaltyUpdate μ α β c₁ c₂ τ)
    (hμ : 0 < μ 0) (ht : Tendsto μ atTop (𝓝 0)) : ∀ᶠ k in atTop, β k ≤ τ := by
  filter_upwards [((tendsto_add_atTop_iff_nat 1).mpr ht).eventually_lt_const hμ] with k hk
  exact le_of_not_gt fun hgt => hk.ne (h.step_of_lt hgt).1

/-- Smoothing tends to zero exactly when the reduction branch is eventually permanent. -/
theorem tendsto_mu_zero_iff (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hμ : 0 < μ 0)
    (hc₂ : 0 < c₂) (hc₂' : c₂ < 1) :
    Tendsto μ atTop (𝓝 0) ↔ ∀ᶠ k in atTop, β k ≤ τ := by
  refine ⟨h.eventually_le_of_tendsto_mu_zero hμ, fun hβ => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hβ
  apply (tendsto_add_atTop_iff_nat N).mp
  refine Tendsto.congr (fun n => (h.tail_of_le hN n).1.symm) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hc₂.le hc₂').mul_const (μ N)

/-- Arbitrarily late violations reset smoothing at the next index. -/
theorem frequently_reset (h : IsPenaltyUpdate μ α β c₁ c₂ τ)
    (hβ : ∃ᶠ k in atTop, τ < β k) : ∃ᶠ k in atTop, μ (k + 1) = μ 0 :=
  hβ.mono fun _ hk => (h.step_of_lt hk).1

/-- With arbitrarily late resets, the penalty reaches each geometric lower bound. -/
theorem exists_pow_le_alpha (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hα : 0 < α 0)
    (hc₁ : 1 < c₁) (hβ : ∃ᶠ k in atTop, τ < β k) (n : ℕ) :
    ∃ k, c₁ ^ n * α 0 ≤ α k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨j, hkj, hj⟩ := frequently_atTop.mp hβ k
    refine ⟨j + 1, ?_⟩
    rw [(h.step_of_lt hj).2, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (hk.trans (h.monotone_alpha hα hc₁ hkj))
      (zero_le_one.trans hc₁.le)

/-- An unboundedly growing penalty requires arbitrarily late violations. -/
theorem frequently_lt_of_tendsto_alpha_atTop (h : IsPenaltyUpdate μ α β c₁ c₂ τ)
    (ht : Tendsto α atTop atTop) : ∃ᶠ k in atTop, τ < β k := by
  by_contra hβ
  obtain ⟨N, hN⟩ := h.eventually_constant_alpha ((not_frequently.mp hβ).mono
    fun _ hk => le_of_not_gt hk)
  obtain ⟨k, hk, hlt⟩ := ((eventually_ge_atTop N).and (ht.eventually_gt_atTop (α N))).exists
  exact hlt.ne (hN k hk).symm

/-- The penalty tends to infinity exactly when violations occur arbitrarily late. -/
theorem tendsto_alpha_atTop_iff (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hα : 0 < α 0)
    (hc₁ : 1 < c₁) : Tendsto α atTop atTop ↔ ∃ᶠ k in atTop, τ < β k := by
  refine ⟨h.frequently_lt_of_tendsto_alpha_atTop, fun hβ => ?_⟩
  apply (h.monotone_alpha hα hc₁).tendsto_atTop_atTop
  intro b
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_atTop_of_one_lt hc₁).atTop_mul_const hα).eventually
    (eventually_ge_atTop b)).exists
  obtain ⟨k, hk⟩ := h.exists_pow_le_alpha hα hc₁ hβ n
  exact ⟨k, hn.trans hk⟩

/-- No infinite path starting with positive smoothing realizes both limits. -/
theorem not_tendsto_both (h : IsPenaltyUpdate μ α β c₁ c₂ τ) (hμ : 0 < μ 0) :
    ¬ (Tendsto μ atTop (𝓝 0) ∧ Tendsto α atTop atTop) := by
  rintro ⟨hm, ha⟩
  exact h.frequently_lt_of_tendsto_alpha_atTop ha
    ((h.eventually_le_of_tendsto_mu_zero hμ hm).mono fun _ hk => hk.not_gt)

/-- The sufficient smoothing threshold used for (16) can hold eventually
on a run exactly when the penalty stops growing. -/
theorem eventually_le_threshold_iff (h : IsPenaltyUpdate μ α β c₁ c₂ τ)
    (hμ : 0 < μ 0) (hα : 0 < α 0) (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hc₂' : c₂ < 1)
    {δ : ℝ → ℝ} (hδ : ∀ a, 0 < a → 0 < δ a) :
    (∀ᶠ k in atTop, μ k ≤ min (δ (α k)) (1 / α k)) ↔ ∀ᶠ k in atTop, β k ≤ τ := by
  constructor
  · intro hs
    by_contra hβ
    have ha := (h.tendsto_alpha_atTop_iff hα hc₁).mpr
      ((not_eventually.mp hβ).mono fun _ hk => lt_of_not_ge hk)
    refine h.not_tendsto_both hμ ⟨?_, ha⟩
    exact squeeze_zero' (Eventually.of_forall fun k => (h.mu_pos hμ hc₂ k).le)
      (hs.mono fun _ hk => hk.trans (min_le_right _ _)) (ha.const_div_atTop 1)
  · intro hβ
    obtain ⟨N, hN⟩ := h.eventually_constant_alpha hβ
    have ha := h.alpha_pos hα hc₁ N
    have hm := (h.tendsto_mu_zero_iff hμ hc₂ hc₂').mpr hβ
    filter_upwards [eventually_ge_atTop N,
      hm.eventually_le_const (lt_min (hδ _ ha) (one_div_pos.mpr ha))] with k hk hle
    rwa [hN k hk]

end IsPenaltyUpdate

end Optimlib
