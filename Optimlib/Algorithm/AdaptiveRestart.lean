module

public import Optimlib.Algorithm.RestartedFISTA

@[expose] public section

set_option autoImplicit false

open Metric Set
open scoped NNReal

namespace Optimlib.AdaptiveRestart

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

structure State (f : H → ℝ) (g : H → EReal) (t : ℝ) where
  point : H
  residual : ℝ
  residual_eq : residual = ‖gradientMapping f g t point‖
  length : ℕ
  accepted : ℕ
  rejected : ℕ
  iterations : ℕ

noncomputable def initial (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) (m : ℕ) : State f g t :=
  ⟨x, ‖gradientMapping f g t x‖, rfl, m, 0, 0, 0⟩

variable {f : H → ℝ} {g : H → EReal} {t κ η c : ℝ} {x p : H} {m : ℕ} {L : ℝ≥0}

noncomputable def State.trial (s : State f g t) : State f g t :=
  let z := acceleratedProximalGradient f g t s.point s.length
  ⟨z, ‖gradientMapping f g t z‖, rfl, s.length, s.accepted + 1, s.rejected,
    s.iterations + s.length⟩

def State.reject (s : State f g t) : State f g t :=
  { s with length := 2 * s.length, rejected := s.rejected + 1, iterations := s.iterations + s.length }

abbrev accepts (s z : State f g t) : Prop :=
  compositeObjective f g z.point ≤ compositeObjective f g s.point ∧ z.residual ≤ s.residual / 2

noncomputable def step (s : State f g t) : State f g t :=
  if s.residual = 0 then s else
    let z := s.trial
    if accepts s z then z else s.reject

noncomputable def run (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) (m : ℕ) : ℕ → State f g t :=
  fun n => step^[n] (initial f g t x m)

def State.evaluations (s : State f g t) : ℕ := 1 + s.accepted + s.rejected

def State.work (s : State f g t) : ℕ := s.iterations + s.evaluations

theorem run_succ (n : ℕ) : run f g t x m (n + 1) = step (run f g t x m n) :=
  Function.iterate_succ_apply' _ _ _

theorem step_of_zero {s : State f g t} (h : s.residual = 0) : step s = s := ite_eq_left h

theorem step_of_accepts {s : State f g t} (h : s.residual ≠ 0) (ha : accepts s s.trial) :
    step s = s.trial := by simp only [step, ite_eq_right h, ite_eq_left ha]

theorem step_of_reject {s : State f g t} (h : s.residual ≠ 0) (ha : ¬accepts s s.trial) :
    step s = s.reject := by simp only [step, ite_eq_right h, ite_eq_right ha]

theorem step_cost {s : State f g t} (h : s.residual ≠ 0) :
    (step s).iterations = s.iterations + s.length ∧ (step s).evaluations = s.evaluations + 1 := by
  by_cases ha : accepts s s.trial
  · rw [step_of_accepts h ha]
    exact ⟨rfl, by simp only [State.evaluations, State.trial]; omega⟩
  · rw [step_of_reject h ha]
    exact ⟨rfl, rfl⟩

theorem accounting (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) (m n : ℕ) :
    let s := run f g t x m n
    s.length = m * 2 ^ s.rejected ∧
      s.iterations + m ≤ (s.accepted + 1) * s.length ∧
      s.accepted + s.rejected ≤ n ∧ (s.residual ≠ 0 → s.accepted + s.rejected = n) := by
  induction n with
  | zero => simp [run, initial]
  | succ n ih =>
    rw [run_succ]
    let s := run f g t x m n
    obtain ⟨hlen, hcost, hle, heq⟩ := ih
    by_cases hz : s.residual = 0
    · rw [step_of_zero hz]
      exact ⟨hlen, hcost, hle.trans (Nat.le_succ n), fun h => (h hz).elim⟩
    have hn : s.accepted + s.rejected = n := heq hz
    by_cases ha : accepts s s.trial
    · rw [step_of_accepts hz ha]
      refine ⟨hlen, ?_, ?_, fun _ => ?_⟩
      · change s.iterations + s.length + m ≤ (s.accepted + 1 + 1) * s.length
        rw [Nat.add_mul, one_mul, Nat.add_right_comm]
        exact Nat.add_le_add_right hcost _
      · change s.accepted + 1 + s.rejected ≤ n + 1
        omega
      · change s.accepted + 1 + s.rejected = n + 1
        omega
    · rw [step_of_reject hz ha]
      refine ⟨?_, ?_, ?_, fun _ => ?_⟩
      · change 2 * s.length = m * 2 ^ (s.rejected + 1)
        rw [show s.length = _ from hlen, pow_succ]
        ring
      · change s.iterations + s.length + m ≤ (s.accepted + 1) * (2 * s.length)
        have h : s.iterations + m ≤ (s.accepted + 1) * s.length := hcost
        nlinarith only [h, Nat.zero_le (s.accepted * s.length)]
      · change s.accepted + (s.rejected + 1) ≤ n + 1
        omega
      · change s.accepted + (s.rejected + 1) = n + 1
        omega

theorem residual_le (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) (m n : ℕ) :
    let s := run f g t x m n
    ‖gradientMapping f g t s.point‖ ≤ ‖gradientMapping f g t x‖ / 2 ^ s.accepted := by
  induction n with
  | zero => simp [run, initial]
  | succ n ih =>
    rw [run_succ]
    let s := run f g t x m n
    by_cases hz : s.residual = 0
    · rw [step_of_zero hz]; exact ih
    by_cases ha : accepts s s.trial
    · rw [step_of_accepts hz ha]
      change ‖gradientMapping f g t s.trial.point‖ ≤ ‖gradientMapping f g t x‖ / 2 ^ (s.accepted + 1)
      rw [← s.trial.residual_eq, pow_succ, div_mul_eq_div_div]
      refine ha.2.trans (div_le_div_of_nonneg_right ?_ (by norm_num))
      rw [s.residual_eq]
      exact ih
    · rw [step_of_reject hz ha]; exact ih

theorem run_mem (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (hm : 0 < m) (hx : x ∈ compositeSublevel f g c)
    (n : ℕ) : (run f g t x m n).point ∈ compositeSublevel f g c := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [run_succ]
    let s := run f g t x m n
    by_cases hz : s.residual = 0
    · rw [step_of_zero hz]; exact ih
    by_cases ha : accepts s s.trial
    · rw [step_of_accepts hz ha]
      have hl : 0 < s.length := by
        rw [show s.length = _ from (accounting f g t x m n).1]
        positivity
      exact ⟨acceleratedProximalGradient_mem hg hgc hgl ht
        (acceleratedProximalGradient_succ f g t s.point) hl,
        ((fista_block_objective_le_iff hg hgc hgl ht hl ih.1).mp ha.1).trans ih.2⟩
    · rw [step_of_reject hz ha]; exact ih

def HasStartBound (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) (m : ℕ) (κ : ℝ) : Prop :=
  (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty ∧
    ∀ n, let s := run f g t x m n
         infDist s.point (minimizers (compositeValue f g) (effectiveDomain g)) ≤ κ * s.residual

theorem startBound_of_luoTseng (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (hm : 0 < m)
    (hb : HasLuoTsengErrorBound f g t κ η c) (hx : x ∈ compositeSublevel f g c)
    (hη : ‖gradientMapping f g t x‖ ≤ η) : HasStartBound f g t x m κ := by
  refine ⟨hb.1, fun n => ?_⟩
  dsimp only
  rw [State.residual_eq]
  exact hb.2 _ (run_mem hg hgc hgl ht hm hx n) ((residual_le f g t x m n).trans
    ((div_le_self (norm_nonneg _) (one_le_pow₀ (by norm_num))).trans hη))

theorem distance_le (hb : HasStartBound f g t x m κ) (hκ : 0 ≤ κ) (n : ℕ) :
    let s := run f g t x m n
    infDist s.point (minimizers (compositeValue f g) (effectiveDomain g)) ≤
      κ * (‖gradientMapping f g t x‖ / 2 ^ s.accepted) := by
  refine (hb.2 n).trans (mul_le_mul_of_nonneg_left ?_ hκ)
  rw [State.residual_eq]
  exact residual_le f g t x m n

variable (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hc hd hg hgc hgl ht

theorem stopped_iff (s : State f g t) :
    s.residual = 0 ↔ s.point ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
  rw [s.residual_eq, norm_eq_zero, gradientMapping_eq_zero_iff hc hd hg hgc hgl ht]

include hlip hLt

private theorem residual_sq_le_gap (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    {s : State f g t} (hx : s.point ∈ effectiveDomain g) :
    t * s.residual ^ 2 / 2 ≤ compositeValue f g s.point - compositeValue f g p := by
  rw [s.residual_eq]
  exact (gradientMapping_descent hc hd hlip hg hgc hgl ht hLt hx).trans
    (sub_le_sub_left (hp.2 (proximalGradientStep_mem hg hgc hgl ht s.point)) _)

theorem trial_gap_le (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    {s : State f g t} (hl : 0 < s.length)
    (hb : infDist s.point (minimizers (compositeValue f g) (effectiveDomain g)) ≤ κ * s.residual) :
    compositeValue f g s.trial.point - compositeValue f g p ≤
      2 * (κ * s.residual) ^ 2 / (t * ((s.length : ℝ) + 1) ^ 2) := by
  refine (acceleratedProximalGradient_gap_le_infDist hc hd hlip hg hgc hgl ht hLt hp hl
    s.point).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ infDist_nonneg hb 2) two_pos.le

theorem trial_residual_le (hne : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    {s : State f g t} (hl : 0 < s.length)
    (hb : infDist s.point (minimizers (compositeValue f g) (effectiveDomain g)) ≤ κ * s.residual) :
    s.trial.residual ≤ 2 * κ / (t * ((s.length : ℝ) + 1)) * s.residual := by
  obtain ⟨p, hp⟩ := hne
  have hz : s.trial.point ∈ effectiveDomain g := acceleratedProximalGradient_mem hg hgc hgl ht
    (acceleratedProximalGradient_succ f g t s.point) hl
  have h := (residual_sq_le_gap hc hd hlip hg hgc hgl ht hLt hp hz).trans
    (trial_gap_le hc hd hlip hg hgc hgl ht hLt hp hl hb)
  apply le_of_sq_le_sq
  · field_simp at h ⊢
    linarith only [h]
  · rw [div_mul_eq_mul_div, mul_assoc 2 κ]
    exact div_nonneg (mul_nonneg two_pos.le (infDist_nonneg.trans hb)) (by positivity)

theorem accepts_of_length (hne : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    {s : State f g t} (hx : s.point ∈ effectiveDomain g) (hl : 0 < s.length)
    (hb : infDist s.point (minimizers (compositeValue f g) (effectiveDomain g)) ≤ κ * s.residual)
    (hlen : 4 * κ ≤ t * ((s.length : ℝ) + 1)) : accepts s s.trial := by
  have hpos : 0 ≤ s.residual := s.residual_eq.symm ▸ norm_nonneg _
  have hhalf : 2 * κ / (t * ((s.length : ℝ) + 1)) * s.residual ≤ s.residual / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hlen hpos]
  refine ⟨(fista_block_objective_le_iff hg hgc hgl ht hl hx).mpr ?_,
    (trial_residual_le hc hd hlip hg hgc hgl ht hLt hne hl hb).trans hhalf⟩
  obtain ⟨p, hp⟩ := hne
  have hsq := pow_le_pow_left₀ (show 0 ≤ 2 * κ / (t * ((s.length : ℝ) + 1)) * s.residual by
    rw [div_mul_eq_mul_div, mul_assoc 2 κ]
    exact div_nonneg (mul_nonneg two_pos.le (infDist_nonneg.trans hb)) (by positivity))
    (hhalf.trans (show s.residual / 2 ≤ s.residual by linarith only [hpos])) 2
  have hgap := trial_gap_le hc hd hlip hg hgc hgl ht hLt hp hl hb
  have h0 := residual_sq_le_gap hc hd hlip hg hgc hgl ht hLt hp hx
  suffices 2 * (κ * s.residual) ^ 2 / (t * ((s.length : ℝ) + 1) ^ 2) ≤ t * s.residual ^ 2 / 2 by
    exact (sub_le_sub_iff_right _).mp (hgap.trans (this.trans h0))
  field_simp at hsq ⊢
  linarith only [hsq]

theorem gap_le (hb : HasStartBound f g t x m κ) (hκ : 0 ≤ κ) (hm : 0 < m)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (n : ℕ) :
    let s := run f g t x m n
    0 < s.accepted → compositeValue f g s.point - compositeValue f g p ≤
      2 * (κ * (‖gradientMapping f g t x‖ / 2 ^ (s.accepted - 1))) ^ 2 / (t * ((m : ℝ) + 1) ^ 2) := by
  induction n with
  | zero => simp [run, initial]
  | succ n ih =>
    rw [run_succ]
    let s := run f g t x m n
    by_cases hz : s.residual = 0
    · rw [step_of_zero hz]; exact ih
    by_cases ha : accepts s s.trial
    · rw [step_of_accepts hz ha]
      dsimp only
      intro _
      have hl : m ≤ s.length := by
        rw [show s.length = _ from (accounting f g t x m n).1]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      refine (trial_gap_le hc hd hlip hg hgc hgl ht hLt hp (hm.trans_le hl) (hb.2 n)).trans ?_
      change 2 * (κ * s.residual) ^ 2 / (t * ((s.length : ℝ) + 1) ^ 2) ≤
        2 * (κ * (‖gradientMapping f g t x‖ / 2 ^ s.accepted)) ^ 2 / (t * ((m : ℝ) + 1) ^ 2)
      rw [s.residual_eq]
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (residual_le f g t x m n) hκ) 2) two_pos.le
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (add_le_add_left (by exact_mod_cast hl) 1) 2) ht.le
    · rw [step_of_reject hz ha]; exact ih

noncomputable def rejectionLimit (t κ : ℝ) (m : ℕ) : ℕ :=
  Nat.clog 2 ⌈(4 * κ / t - 1) / (m : ℝ)⌉₊

omit hc hd hlip hg hgc hgl hLt in
theorem rejectionLimit_spec (κ : ℝ) (hm : 0 < m) :
    4 * κ ≤ t * (((m * 2 ^ rejectionLimit t κ m : ℕ) : ℝ) + 1) := by
  have h := (Nat.ceil_le (a := (4 * κ / t - 1) / (m : ℝ))).mp
    (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [div_le_iff₀ (by positivity), sub_le_iff_le_add, div_le_iff₀' ht] at h
  rw [Nat.cast_mul, mul_comm (m : ℝ)]
  exact h

theorem rejected_le (hb : HasStartBound f g t x m κ) (hm : 0 < m) (hx : x ∈ effectiveDomain g)
    (n : ℕ) : (run f g t x m n).rejected ≤ rejectionLimit t κ m := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [run_succ]
    let s := run f g t x m n
    by_cases hz : s.residual = 0
    · rw [step_of_zero hz]; exact ih
    by_cases ha : accepts s s.trial
    · rw [step_of_accepts hz ha]; exact ih
    rw [step_of_reject hz ha]
    refine Nat.succ_le_of_lt (lt_of_le_of_ne ih fun he => ha ?_)
    have hl : s.length = m * 2 ^ rejectionLimit t κ m := (accounting f g t x m n).1.trans
      (by rw [he])
    have hs := run_mem hg hgc hgl ht hm (show x ∈ compositeSublevel f g (compositeValue f g x)
      from ⟨hx, le_rfl⟩) n
    exact accepts_of_length hc hd hlip hg hgc hgl ht hLt hb.1 hs.1 (by rw [hl]; positivity)
      (hb.2 n) (by rw [hl]; exact rejectionLimit_spec ht κ hm)

omit hc hd hlip hg hgc hgl ht hLt in
private theorem accepted_intermediate {N k : ℕ} (h : N ≤ (run f g t x m k).accepted) :
    ∃ n ≤ k, (run f g t x m n).accepted = N := by
  induction k with
  | zero => exact ⟨0, le_rfl, le_antisymm (Nat.zero_le _) h⟩
  | succ k ih =>
    by_cases ha : N ≤ (run f g t x m k).accepted
    · obtain ⟨n, hn, he⟩ := ih ha
      exact ⟨n, hn.trans (Nat.le_succ k), he⟩
    refine ⟨k + 1, le_rfl, le_antisymm ?_ h⟩
    rw [run_succ]
    refine le_trans ?_ (Nat.succ_le_of_lt (lt_of_not_ge ha))
    unfold step
    dsimp only
    split
    · exact Nat.le_succ _
    split
    · exact le_rfl
    · exact Nat.le_succ _

theorem complexity (hb : HasStartBound f g t x m κ) (hm : 0 < m) (hx : x ∈ effectiveDomain g)
    (N : ℕ) :
    let R := rejectionLimit t κ m
    ∃ n ≤ N + R, let s := run f g t x m n
      (s.accepted = N ∨ s.residual = 0) ∧ s.residual ≤ ‖gradientMapping f g t x‖ / 2 ^ N ∧
        s.rejected ≤ R ∧ s.iterations + m ≤ (N + 1) * (m * 2 ^ R) ∧
        s.evaluations ≤ 1 + N + R ∧ s.work + m ≤ (N + 1) * (m * 2 ^ R) + 1 + N + R := by
  intro R
  let u := run f g t x m
  obtain ⟨n, hn, hN, hdone⟩ : ∃ n ≤ N + R, (u n).accepted ≤ N ∧
      ((u n).accepted = N ∨ (u n).residual = 0) := by
    by_cases ha : N ≤ (u (N + R)).accepted
    · obtain ⟨n, hn, he⟩ := accepted_intermediate ha
      exact ⟨n, hn, he.le, .inl he⟩
    refine ⟨N + R, le_rfl, le_of_not_ge ha, .inr ?_⟩
    by_contra hne
    have he : (u (N + R)).accepted + (u (N + R)).rejected = N + R :=
      (accounting f g t x m (N + R)).2.2.2 hne
    have hr : (u (N + R)).rejected ≤ R := rejected_le hc hd hlip hg hgc hgl ht hLt hb hm hx _
    omega
  have hr : (u n).rejected ≤ R := rejected_le hc hd hlip hg hgc hgl ht hLt hb hm hx n
  have hl : (u n).length ≤ m * 2 ^ R := (accounting f g t x m n).1.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hr))
  have hi : (u n).iterations + m ≤ (N + 1) * (m * 2 ^ R) := (accounting f g t x m n).2.1.trans
    (Nat.mul_le_mul (Nat.succ_le_succ hN) hl)
  have he : (u n).evaluations ≤ 1 + N + R := Nat.add_le_add (Nat.add_le_add_left hN 1) hr
  refine ⟨n, hn, hdone, ?_, hr, hi, he, ?_⟩
  · rcases hdone with h | h
    · rw [← h, State.residual_eq]
      exact residual_le f g t x m n
    · rw [h]
      positivity
  · change (u n).iterations + (u n).evaluations + m ≤ _
    omega

theorem complexity_residual (hb : HasStartBound f g t x m κ) (hm : 0 < m)
    (hx : x ∈ effectiveDomain g) {ε : ℝ} (hε : 0 < ε) :
    let N := Nat.clog 2 ⌈‖gradientMapping f g t x‖ / ε⌉₊
    let R := rejectionLimit t κ m
    ∃ n ≤ N + R, let s := run f g t x m n
      ‖gradientMapping f g t s.point‖ ≤ ε ∧ s.work + m ≤ (N + 1) * (m * 2 ^ R) + 1 + N + R := by
  intro N R
  obtain ⟨n, hn, _, hs, _, _, _, hw⟩ := complexity hc hd hlip hg hgc hgl ht hLt hb hm hx N
  refine ⟨n, hn, ?_, hw⟩
  rw [← State.residual_eq]
  refine hs.trans ?_
  have h : ‖gradientMapping f g t x‖ / ε ≤ ((2 ^ N : ℕ) : ℝ) :=
    Nat.ceil_le.mp (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [div_le_iff₀ hε, Nat.cast_pow, Nat.cast_ofNat, mul_comm] at h
  exact (div_le_iff₀ (by positivity)).mpr h

end Optimlib.AdaptiveRestart
