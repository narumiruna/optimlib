module

public import Optimlib.Analysis.Averaged

@[expose] public section

set_option autoImplicit false

open Filter Metric Topology

namespace Optimlib

theorem FejerMonotone.dist_limit_le_two_mul_infDist {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {s : Set X} {z : X} (hx : FejerMonotone x s) (hs : s.Nonempty)
    (hz : Tendsto x atTop (𝓝 z)) (k : ℕ) : dist (x k) z ≤ 2 * infDist (x k) s := by
  refine (div_le_iff₀' (by norm_num : (0 : ℝ) < 2)).mp ((le_infDist hs).mpr fun p hp => ?_)
  have hm : Antitone fun i => dist (x i) p := antitone_nat_of_succ_le (hx p hp)
  have hle := hm.le_of_tendsto (hz.dist tendsto_const_nhds) k
  rw [div_le_iff₀' (by norm_num : (0 : ℝ) < 2), two_mul]
  exact (dist_triangle_right _ _ p).trans (add_le_add le_rfl hle)

variable {H : Type*} [NormedAddCommGroup H]

structure HasFixedPointErrorBoundOn (T : H → H) (κ : ℝ) (s : Set H) : Prop where
  nonempty : {p | T p = p}.Nonempty
  pos : 0 < κ
  bound : ∀ x ∈ s, infDist x {p | T p = p} ≤ κ * ‖T x - x‖

namespace IsAveraged

variable [InnerProductSpace ℝ H] {T : H → H} {α κ ε : ℝ} {p x : H} {s : Set H}

theorem infDist_sq_decrease (h : IsAveraged α T) (hne : {p | T p = p}.Nonempty) (x : H) :
    infDist (T x) {p | T p = p} ^ 2 ≤
      infDist x {p | T p = p} ^ 2 - (1 - α) / α * ‖T x - x‖ ^ 2 := by
  rw [le_sub_iff_add_le]
  apply (Real.sqrt_le_iff.mp ((le_infDist hne).mpr ?_)).2
  intro p hp
  refine Real.sqrt_le_iff.mpr ⟨dist_nonneg, ?_⟩
  rw [← le_sub_iff_add_le, dist_eq_norm]
  refine le_trans ?_ (h.decrease hp x)
  simpa only [dist_eq_norm] using
    pow_le_pow_left₀ infDist_nonneg (infDist_le_dist_of_mem (x := T x) hp) 2

theorem infDist_sq_le_of_errorBoundOn (h : IsAveraged α T)
    (hb : HasFixedPointErrorBoundOn T κ s) (hx : x ∈ s) :
    infDist (T x) {p | T p = p} ^ 2 ≤
      (1 - (1 - α) / (α * κ ^ 2)) * infDist x {p | T p = p} ^ 2 := by
  refine (h.infDist_sq_decrease hb.nonempty x).trans ?_
  rw [sub_mul, one_mul, sub_le_sub_iff_left, ← div_div, div_mul_eq_mul_div, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sub_nonneg.mpr h.lt_one.le) h.pos.le)
  rw [div_le_iff₀' (pow_pos hb.pos 2), ← mul_pow]
  exact pow_le_pow_left₀ infDist_nonneg (hb.bound x hx) 2

theorem exists_infDist_linearRate_of_eventually (h : IsAveraged α T) (hp : T p = p) (w : H)
    {C : ℝ} (hC : 0 < C) (hb : ∀ᶠ k : ℕ in atTop,
      infDist (T^[k] w) {u | T u = u} ≤ C * ‖T^[k+1] w - T^[k] w‖) :
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧
      ∀ k : ℕ, infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k := by
  let D := {u | T u = u}
  let r := (1 - α) / α
  have hr : 0 < r := div_pos (sub_pos.mpr h.lt_one) h.pos
  let K := C + Real.sqrt r
  have hK : 0 < K := by unfold K; positivity
  have hK' : r < K ^ 2 := by
    have hlt : Real.sqrt r < K := lt_add_of_pos_left _ hC
    exact (Real.sq_sqrt hr.le).symm.trans_lt (pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) two_ne_zero)
  have hf : 0 < 1 - r / K ^ 2 := sub_pos.mpr ((div_lt_one (pow_pos hK 2)).mpr hK')
  let q := Real.sqrt (1 - r / K ^ 2)
  have hq : 0 < q := Real.sqrt_pos.mpr hf
  have hq' : q < 1 := (Real.sqrt_lt' one_pos).mpr (by
    rw [one_pow]; exact sub_lt_self _ (div_pos hr (pow_pos hK 2)))
  have he : HasFixedPointErrorBoundOn T K {x | infDist x D ≤ C * ‖T x - x‖} := by
    refine ⟨⟨p, hp⟩, hK, fun x hx => le_trans hx ?_⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (norm_nonneg _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hb
  have hstep (k : ℕ) (hk : N ≤ k) : infDist (T^[k+1] w) D ≤ q * infDist (T^[k] w) D := by
    have hk' := hN k hk
    rw [Function.iterate_succ_apply'] at hk' ⊢
    apply le_of_sq_le_sq _ (mul_nonneg hq.le infDist_nonneg)
    rw [mul_pow, show q ^ 2 = 1 - (1 - α) / (α * K ^ 2) by
      rw [show q ^ 2 = _ from Real.sq_sqrt hf.le, div_div]]
    exact h.infDist_sq_le_of_errorBoundOn he hk'
  let M := (dist w p + 1) / q ^ N
  have hM : 0 < M := by unfold M; positivity
  have hinit (k : ℕ) (hk : k ≤ N) : infDist (T^[k] w) D ≤ M * q ^ k := by
    have hm : Antitone fun i : ℕ => dist (T^[i] w) p :=
      antitone_nat_of_succ_le (h.fejer w p hp)
    calc
      _ ≤ dist (T^[k] w) p := infDist_le_dist_of_mem hp
      _ ≤ dist w p := hm (Nat.zero_le k)
      _ ≤ M * q ^ N := by rw [div_mul_cancel₀ _ (pow_pos hq N).ne']; exact (lt_add_one _).le
      _ ≤ M * q ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq'.le hk) hM.le
  refine ⟨M, q, hM, hq, hq', fun k => ?_⟩
  induction k with
  | zero => exact hinit 0 (Nat.zero_le _)
  | succ k ih =>
    rcases le_or_gt N k with hk | hk
    · rw [pow_succ', mul_left_comm]
      exact (hstep k hk).trans (mul_le_mul_of_nonneg_left ih hq.le)
    · exact hinit _ hk

theorem eventually_residual_bound (h : IsAveraged α T) (w : H) (hε : 0 < ε)
    (hb : HasFixedPointErrorBoundOn T κ {x | ‖T x - x‖ < ε}) :
    ∀ᶠ k : ℕ in atTop, infDist (T^[k] w) {u | T u = u} ≤ κ * ‖T^[k+1] w - T^[k] w‖ := by
  obtain ⟨p, hp⟩ := hb.nonempty
  filter_upwards [Metric.tendsto_nhds.mp (h.tendsto_increment hp w) ε hε] with k hk
  rw [dist_zero_right, Function.iterate_succ_apply'] at hk
  rw [Function.iterate_succ_apply']
  exact hb.bound _ hk

variable [FiniteDimensional ℝ H]

theorem exists_linearRate_of_eventually (h : IsAveraged α T) (hp : T p = p) (w : H)
    {C : ℝ} (hC : 0 < C) (hb : ∀ᶠ k : ℕ in atTop,
      infDist (T^[k] w) {u | T u = u} ≤ C * ‖T^[k+1] w - T^[k] w‖) :
    ∃ z : H, T z = z ∧ Tendsto (fun k : ℕ => T^[k] w) atTop (𝓝 z) ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖T^[k] w - z‖ ≤ M * q ^ k := by
  obtain ⟨z, hz, ht⟩ := h.exists_tendsto_iterate hp w
  obtain ⟨M, q, hM, hq, hq', hle⟩ := h.exists_infDist_linearRate_of_eventually hp w hC hb
  refine ⟨z, hz, ht, 2 * M, q, by positivity, hq, hq', fun k => ?_⟩
  rw [← dist_eq_norm, mul_assoc]
  exact ((h.fejer w).dist_limit_le_two_mul_infDist ⟨p, hp⟩ ht k).trans
    (mul_le_mul_of_nonneg_left (hle k) zero_le_two)

theorem exists_linearRate_of_residual_bound (h : IsAveraged α T) (w : H) (hε : 0 < ε)
    (hb : HasFixedPointErrorBoundOn T κ {x | ‖T x - x‖ < ε}) :
    ∃ z : H, T z = z ∧ Tendsto (fun k : ℕ => T^[k] w) atTop (𝓝 z) ∧
      ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ, ‖T^[k] w - z‖ ≤ M * q ^ k := by
  obtain ⟨p, hp⟩ := hb.nonempty
  exact h.exists_linearRate_of_eventually hp w hb.pos (h.eventually_residual_bound w hε hb)

end IsAveraged

end Optimlib
