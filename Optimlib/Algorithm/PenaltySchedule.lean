module

public import Optimlib.Algorithm.PenaltyPowerLimit
import Optimlib.Analysis.Convergence

@[expose] public section

set_option autoImplicit false

open Filter Topology

namespace Optimlib

structure PenaltyState (H : Type*) where
  x : H
  μ : ℝ
  α : ℝ
  η : ℝ

namespace PenaltyState

def Valid {H : Type*} (s : PenaltyState H) : Prop := 0 < s.μ ∧ 0 < s.α ∧ 0 < s.η

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

noncomputable def factor (s : PenaltyState X) (τ : ℝ) : ℝ :=
  if τ < socPenaltyViolation s.x then 4 else 2

noncomputable def update (s : PenaltyState X) (τ : ℝ) (y : X) : PenaltyState X :=
  ⟨y, s.μ / s.factor τ, s.factor τ * s.α, s.η / 2⟩

variable {τ ε : ℝ}

theorem two_le_factor (s : PenaltyState X) (τ : ℝ) : 2 ≤ s.factor τ := by
  unfold factor
  split <;> norm_num

theorem Valid.update {s : PenaltyState X} (h : s.Valid) (τ : ℝ) (y : X) : (s.update τ y).Valid := by
  have hr := lt_of_lt_of_le zero_lt_two (s.two_le_factor τ)
  exact ⟨div_pos h.1 hr, mul_pos hr h.2.1, half_pos h.2.2⟩

theorem update_scale (s : PenaltyState X) (τ : ℝ) (y : X) :
    (s.update τ y).α * (s.update τ y).μ ^ 2 = s.α * s.μ ^ 2 / s.factor τ := by
  have hr := lt_of_lt_of_le zero_lt_two (s.two_le_factor τ)
  simp only [update]
  field_simp

theorem parameter_limits {u : ℕ → PenaltyState X} (h₀ : (u 0).Valid)
    (h : ∀ k, u (k + 1) = (u k).update τ (u (k + 1)).x) :
    (∀ k, (u k).Valid) ∧ Tendsto (fun k => (u k).α) atTop atTop ∧
    Tendsto (fun k => (u k).α * (u k).μ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun k => (u k).η) atTop (𝓝 0) := by
  have hv (k : ℕ) : (u k).Valid := by
    induction k with
    | zero => exact h₀
    | succ k ih => rw [h k]; exact ih.update _ _
  have ha (k : ℕ) : (u (k + 1)).α = (u k).factor τ * (u k).α := by rw [h k]; rfl
  have hm (k : ℕ) : (u (k + 1)).μ = (u k).μ / (u k).factor τ ^ ((2 : ℝ) / 2) := by
    rw [h k, div_self two_ne_zero, Real.rpow_one]
    rfl
  obtain ⟨_, ht, hs⟩ := sqrtPowerPenalty_schedule (a := fun k => (u k).α)
    (m := fun k => (u k).μ) (r := fun k => (u k).factor τ) h₀.2.1 h₀.1 zero_lt_two
    one_lt_two (fun k => (u k).two_le_factor τ) ha hm
  refine ⟨hv, ht, ?_, ?_⟩
  · simpa only [Real.rpow_two] using hs
  · refine tendsto_zero_of_le_geometric (q := 1/2) (C := (u 0).η) (by norm_num) (by norm_num)
      (fun k => (hv k).2.2.le) ?_
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [h k, pow_succ', mul_assoc]
      simp only [update]
      linarith only [ih]

variable [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)] {ρ ξ : ℝ}

structure Step (F : X → X) (τ ε : ℝ) (s t : PenaltyState X) : Prop where
  guard : ε ≤ socPenaltyResidual F s.x
  solve : IsInexactPowerPenaltySolution sqrtNegSmoothing F s.μ s.α 1 s.η t.x
  next : t = s.update τ t.x

theorem no_infinite_run {F : X → X} {p : X}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hf : UniformBlockP F ρ ξ)
    (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i)) (hF : ContinuousAt F p)
    (hε : 0 < ε) {u : ℕ → PenaltyState X} (h₀ : (u 0).Valid) :
    ¬ ∀ k, Step F τ ε (u k) (u (k + 1)) := by
  intro h
  obtain ⟨hv, ha, hc, he⟩ := parameter_limits h₀ (fun k => (h k).next)
  have hx := tendsto_inexact_sqrtPenalty (x := fun k => (u (k + 1)).x) hρ hξ hf hp ha
    (fun k => (hv k).1) hc he (fun k => (h k).solve)
  obtain ⟨k, hk⟩ := (eventually_socPenaltyResidual_lt hε hF hp hx).exists
  exact hk.not_ge (h (k + 1)).guard

def StopsAt (F : X → X) (τ ε : ℝ) (u : ℕ → PenaltyState X) (n : ℕ) : Prop :=
  (∀ k < n, Step F τ ε (u k) (u (k + 1))) ∧ socPenaltyResidual F (u n).x < ε

theorem exists_stopping_time {F : X → X} {p : X}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hf : UniformBlockP F ρ ξ)
    (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i)) (hF : ContinuousAt F p)
    (hε : 0 < ε) {u : ℕ → PenaltyState X} (h₀ : (u 0).Valid)
    (h : ∀ k, (u k).Valid → ε ≤ socPenaltyResidual F (u k).x → Step F τ ε (u k) (u (k + 1))) :
    ∃ n, StopsAt F τ ε u n := by
  classical
  have valid (n : ℕ) (hn : ∀ k < n, ε ≤ socPenaltyResidual F (u k).x) : (u n).Valid := by
    induction n with
    | zero => exact h₀
    | succ k ih =>
      have hv := ih fun j hj => hn j (Nat.lt_succ_of_lt hj)
      rw [(h k hv (hn k (Nat.lt_succ_self _))).next]
      exact hv.update _ _
  have hex : ∃ n, socPenaltyResidual F (u n).x < ε := by
    by_contra! hall
    exact no_infinite_run hρ hξ hf hp hF hε h₀ fun k => h k (valid k fun j _ => hall j) (hall k)
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro k hk
  exact h k (valid k fun j hj => le_of_not_gt (Nat.find_min hex (hj.trans hk)))
    (le_of_not_gt (Nat.find_min hex hk))

theorem exists_finite_run {F : X → X} {p : X} {s : PenaltyState X}
    (hρ : 0 < ρ) (hξ : 1 < ξ) (hf : UniformBlockP F ρ ξ)
    (hp : ∀ i, (p i, F p i) ∈ socComplementaritySet (E i)) (hF : ContinuousAt F p)
    (hε : 0 < ε) (h₀ : s.Valid)
    (hs : ∀ t : PenaltyState X, t.Valid → ε ≤ socPenaltyResidual F t.x → ∃ u, Step F τ ε t u) :
    ∃ u : ℕ → PenaltyState X, u 0 = s ∧ ∃ n, StopsAt F τ ε u n := by
  let _ : Nonempty (PenaltyState X) := ⟨s⟩
  choose! f hf' using hs
  refine ⟨fun k => f^[k] s, rfl, exists_stopping_time hρ hξ hf hp hF hε h₀ ?_⟩
  intro k hv hg
  rw [Function.iterate_succ_apply']
  exact hf' _ hv hg

end PenaltyState

end Optimlib
