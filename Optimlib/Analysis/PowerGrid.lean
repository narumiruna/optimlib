module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

set_option autoImplicit false

open Real

namespace Optimlib.PowerGrid

structure IsGrid (p β : ℝ) (L : ℕ) (u : ℕ → ℝ) : Prop where
  length : 2 ≤ L
  zero : u 0 = 0
  last : u L = 1
  mono : StrictMonoOn u (Set.Icc 0 L)
  first_upper : u 1 ≤ 0.001 / (1 + β)
  first_lower : (0.001 / (1 + β)) ^ p < u 1
  reflect : ∀ i ≤ L, u (L - i) = 1 - u i
  adjacent : ∀ i : ℕ, 0 < i → i + 1 < L →
    (u (i + 1) ≤ 1 / 2 ∧ u (i + 1) = u i ^ p⁻¹) ∨
    (1 - u i ≤ 1 / 2 ∧ 1 - u i = (1 - u (i + 1)) ^ p⁻¹)
  stages : (L : ℝ) ≤ 4 + 2 * log (log ((1 + β) / 0.001) / log 2) / log p

variable {p β : ℝ} {L i : ℕ} {u : ℕ → ℝ}

theorem IsGrid.nonneg (h : IsGrid p β L u) (hi : i ≤ L) : 0 ≤ u i := by
  rw [← h.zero]
  exact h.mono.monotoneOn ⟨le_rfl, Nat.zero_le _⟩ ⟨Nat.zero_le _, hi⟩ (Nat.zero_le _)

theorem IsGrid.le_one (h : IsGrid p β L u) (hi : i ≤ L) : u i ≤ 1 := by
  rw [← h.last]
  exact h.mono.monotoneOn ⟨Nat.zero_le _, hi⟩ ⟨Nat.zero_le _, le_rfl⟩ hi

private noncomputable def point (p : ℝ) (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (p ^ n)

private theorem point_succ (p : ℝ) (n : ℕ) : point p (n + 1) = point p n ^ p := by
  rw [point, point, pow_succ, rpow_mul (by norm_num)]

private theorem exists_depth {a : ℝ} (hp : 1 < p) (ha : 2 < a) :
    ∃ d : ℕ, point p d ≤ a⁻¹ ∧ (a⁻¹) ^ p < point p d ∧
      (d : ℝ) ≤ log (log a / log 2) / log p + 1 := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have ha₀ : 0 < a := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hr : 1 < log a / log 2 := (one_lt_div h₂).mpr (log_lt_log (by norm_num) ha)
  let t := log (log a / log 2) / log p
  have ht : 0 < t := div_pos (log_pos hr) (log_pos hp)
  have hcut (n : ℕ) : point p n ≤ a⁻¹ ↔ t ≤ n := by
    rw [point, one_div, inv_rpow (by norm_num), inv_le_inv₀ (by positivity) ha₀,
      ← log_le_log_iff ha₀ (by positivity), log_rpow (by norm_num), ← div_le_iff₀ h₂,
      ← log_le_log_iff (zero_lt_one.trans hr) (by positivity), log_pow, ← div_le_iff₀ (log_pos hp)]
  refine ⟨⌈t⌉₊, (hcut _).mpr (Nat.le_ceil _), ?_, (Nat.ceil_lt_add_one ht.le).le⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.mpr ht).ne'
  have hprev : a⁻¹ < point p n :=
    lt_of_not_ge fun h => (Nat.ceil_le.mpr ((hcut n).mp h)).not_gt (by omega)
  rw [hn, point_succ]
  exact rpow_lt_rpow (by positivity) hprev hp₀

private theorem left_step {m : ℕ} (hp : 1 < p) (h₀ : u 0 = 0)
    (hu : ∀ i, 0 < i → i ≤ m → u i = point p (m - i)) (i : ℕ) (hi : i < m) :
    u i < u (i + 1) ∧ u (i + 1) ≤ 1 / 2 ∧ (0 < i → u (i + 1) = u i ^ p⁻¹) := by
  have hx : 0 < point p (m - (i + 1)) := rpow_pos_of_pos (by norm_num) _
  have hy : point p (m - (i + 1)) ≤ 1 / 2 :=
    rpow_le_self_of_le_one (by norm_num) (by norm_num) (one_le_pow₀ hp.le)
  rw [hu (i + 1) (Nat.succ_pos _) hi]
  by_cases hi₀ : i = 0
  · subst i
    exact ⟨h₀.trans_lt hx, hy, fun h => (lt_irrefl _ h).elim⟩
  rw [hu i (Nat.pos_of_ne_zero hi₀) hi.le, show m - i = m - (i + 1) + 1 by omega, point_succ]
  exact ⟨rpow_lt_self_of_lt_one hx (hy.trans_lt (by norm_num)) hp, hy, fun _ =>
    (rpow_rpow_inv hx.le (zero_lt_one.trans hp).ne').symm⟩

theorem exists_grid (hp : 1 < p) (hb : 0.03 ≤ β) : ∃ L : ℕ, ∃ u : ℕ → ℝ, IsGrid p β L u := by
  have ha : 2 < (1 + β) / 0.001 := (lt_div_iff₀ (by norm_num)).mpr (by linarith)
  obtain ⟨d, hd, hd', hstages⟩ := exists_depth hp ha
  rw [inv_div] at hd hd'
  let m := d + 1
  let v (i : ℕ) := if i = 0 then 0 else point p (m - i)
  let u (i : ℕ) := if i ≤ m then v i else 1 - v (2 * m - i)
  have hleft (i : ℕ) (hi : i ≤ m) : u i = v i := ite_eq_left hi
  have h₀ : u 0 = 0 := by simp [u, v]
  have hu (i : ℕ) (hi : 0 < i) (him : i ≤ m) : u i = point p (m - i) := by
    rw [hleft i him]
    exact ite_eq_right hi.ne'
  have hmid : v m = 1 / 2 := by simp [v, m, point]
  have hright (i : ℕ) (hi : i ≤ m) : u (2 * m - i) = 1 - u i := by
    rw [hleft i hi]
    rcases hi.eq_or_lt with h | h
    · rw [h, show 2 * m - m = m by omega, hleft m le_rfl, hmid]
      norm_num
    · simp only [u, ite_eq_right (by omega : ¬ 2 * m - i ≤ m),
        Nat.sub_sub_self (by omega : i ≤ 2 * m)]
  have hsym (i : ℕ) (hi : i ≤ 2 * m) : u (2 * m - i) = 1 - u i := by
    by_cases him : i ≤ m
    · exact hright i him
    have h := hright (2 * m - i) (by omega)
    rw [Nat.sub_sub_self hi] at h
    rw [h, sub_sub_cancel]
  have hf := left_step hp h₀ hu
  have hr (i : ℕ) (hi : m ≤ i) (hiL : i < 2 * m) :
      u i < u (i + 1) ∧ 1 - u i ≤ 1 / 2 ∧
      (i + 1 < 2 * m → 1 - u i = (1 - u (i + 1)) ^ p⁻¹) := by
    have h := hf (2 * m - (i + 1)) (by omega)
    rw [show 2 * m - (i + 1) + 1 = 2 * m - i by omega, hsym i hiL.le, hsym (i + 1) hiL] at h
    exact ⟨(sub_lt_sub_iff_left _).mp h.1, h.2.1, fun h' => h.2.2 (by omega)⟩
  have h₁ : u 1 = point p d := hu 1 Nat.zero_lt_one (by omega)
  rw [← h₁] at hd hd'
  refine ⟨2 * m, u, by omega, h₀, ?_, ?_, hd, hd', hsym, ?_, ?_⟩
  · simpa [h₀] using hsym 0 (Nat.zero_le _)
  · refine strictMonoOn_of_lt_succ Set.ordConnected_Icc fun i _ _ hi => ?_
    rcases lt_or_ge i m with him | him
    · exact (hf i him).1
    · exact (hr i him hi.2).1
  · intro i hi hiL
    rcases lt_or_ge i m with him | him
    · exact Or.inl ⟨(hf i him).2.1, (hf i him).2.2 hi⟩
    · have h := hr i him (by omega)
      exact Or.inr ⟨h.2.1, h.2.2 hiL⟩
  · simp only [m, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, mul_div_assoc]
    linarith only [hstages]

end Optimlib.PowerGrid
