module

public import Optimlib.Algorithm.ProximalBacktracking

@[expose] public section

set_option autoImplicit false

open scoped NNReal Topology
open Finset Filter

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {g : H → EReal} {β m : ℝ} {L : ℝ≥0}

theorem exists_backtrackingISTA (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hβ : 1 < β) (hm : 0 < m) (x₀ : H) :
    ∃ M x j, M 0 = m ∧ x 0 = x₀ ∧ ProximalBacktracking f g β M x x j := by
  let S := {r : ℝ // 0 < r} × H
  choose j M z hs using fun s : S =>
    exists_proximalBacktrackingStep (g := g) hd hlip hβ s.1.2 s.2
  let step : S → S := fun s => (⟨M s, (hs s).pos hβ s.1.2⟩, z s)
  let s : ℕ → S := fun k => step^[k] (⟨m, hm⟩, x₀)
  refine ⟨fun k => (s k).1.1, fun k => (s k).2, j ∘ s, rfl, rfl, hβ, hm, fun k => ?_⟩
  have he : s (k + 1) = step (s k) := Function.iterate_succ_apply' _ _ _
  rw [he]
  exact hs (s k)

namespace ProximalBacktracking

variable {M : ℕ → ℝ} {x : ℕ → H} {j : ℕ → ℕ} {p : H} {N : ℕ}
  (h : ProximalBacktracking f g β M x x j)
  (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
include h

include hd hlip in
theorem ista_fixed (hL : (L : ℝ) ≤ M 0) (k : ℕ) :
    x (k + 1) = prox g (1 / M 0) (x k - (1 / M 0) • gradient f (x k)) := by
  rw [(h.step k).update, h.fixed hd hlip hL]
  rfl

private theorem sum_inv_pos (hN : 0 < N) : 0 < ∑ k ∈ range N, (M (k + 1))⁻¹ :=
  sum_pos (fun k _ => inv_pos.mpr (h.pos (k + 1))) (nonempty_range_iff.mpr hN.ne')

include hd hlip in
theorem ista_sum_bound (p : H) (hN : 0 < N) :
    ‖x 0 - p‖ ^ 2 / (2 * ∑ k ∈ range N, (M (k + 1))⁻¹) ≤
      max (M 0) (β * L) * ‖x 0 - p‖ ^ 2 / (2 * N) := by
  let B := max (M 0) (β * L)
  have hsum : (N : ℝ) ≤ B * ∑ k ∈ range N, (M (k + 1))⁻¹ := by
    rw [mul_sum]
    calc
      (N : ℝ) = ∑ _k ∈ range N, (1 : ℝ) := by simp
      _ ≤ _ := sum_le_sum fun k _ => by
        rw [← div_eq_mul_inv, one_le_div (h.pos _)]
        exact h.upper hd hlip _
  have hpos := h.sum_inv_pos hN
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  unfold B at hsum
  linarith only [mul_le_mul_of_nonneg_left hsum (sq_nonneg ‖x 0 - p‖)]

include hc hd hg hgc hgl

theorem ista_descent {k : ℕ} (hk : x k ∈ effectiveDomain g) :
    compositeValue f g (x (k + 1)) + M (k + 1) * ‖x (k + 1) - x k‖ ^ 2 / 2 ≤
      compositeValue f g (x k) := by
  have hs := h.step_le hc hd hg hgc hgl hk k
  rw [sub_self, norm_zero] at hs
  linarith only [hs]

theorem ista_antitone : Antitone (fun k => compositeObjective f g (x k)) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases hk : g (x k) = ⊤
  · simp [compositeObjective, hk]
  rw [compositeObjective_eq_coe_compositeValue hg (h.mem hg hgc hgl (Nat.succ_pos k)),
    compositeObjective_eq_coe_compositeValue hg hk, EReal.coe_le_coe_iff]
  have hm := h.pos (k + 1)
  exact (le_add_of_nonneg_right (by positivity)).trans (h.ista_descent hc hd hg hgc hgl hk)

theorem ista_fejer : FejerMonotone x (minimizers (compositeValue f g) (effectiveDomain g)) := by
  intro q hq k
  have hgap := sub_nonneg.mpr (isMinOn_iff.mp hq.2 _ (h.mem hg hgc hgl (Nat.succ_pos k)))
  have hs := hgap.trans (h.step_le hc hd hg hgc hgl hq.1 k)
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  rw [le_div_iff₀ (by norm_num), zero_mul] at hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (h.pos _))

include hp in
theorem ista_gap_le_sum (hN : 0 < N) :
    compositeValue f g (x N) - compositeValue f g p ≤
      ‖x 0 - p‖ ^ 2 / (2 * ∑ k ∈ range N, (M (k + 1))⁻¹) := by
  let e := compositeValue f g (x N) - compositeValue f g p
  have htel : ∑ i ∈ range N, e * 2 * (M (i + 1))⁻¹ ≤ ‖x 0 - p‖ ^ 2 - ‖x N - p‖ ^ 2 := by
    apply sum_range_le_of_telescope (v := fun i => ‖x i - p‖ ^ 2)
    intro i hi
    have hle := h.ista_antitone hc hd hg hgc hgl (Nat.succ_le_of_lt hi)
    dsimp only at hle
    rw [compositeObjective_eq_coe_compositeValue hg (h.mem hg hgc hgl hN),
      compositeObjective_eq_coe_compositeValue hg (h.mem hg hgc hgl (Nat.succ_pos i)),
      EReal.coe_le_coe_iff] at hle
    rw [← div_eq_mul_inv, div_le_iff₀ (h.pos _)]
    unfold e
    linarith only [hle, h.step_le hc hd hg hgc hgl hp.1 i]
  have hpos := h.sum_inv_pos hN
  rw [le_div_iff₀ (by positivity), ← mul_assoc, mul_sum]
  exact htel.trans (sub_le_self _ (sq_nonneg _))

include hlip

include hp in
theorem ista_gap_le (hN : 0 < N) :
    compositeValue f g (x N) - compositeValue f g p ≤
      max (M 0) (β * L) * ‖x 0 - p‖ ^ 2 / (2 * N) :=
  (h.ista_gap_le_sum hc hd hg hgc hgl hp hN).trans (h.ista_sum_bound hd hlip p hN)

theorem ista_tendsto (hne : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty) :
    ∃ q ∈ minimizers (compositeValue f g) (effectiveDomain g), Tendsto x atTop (𝓝 q) := by
  obtain ⟨p, hp⟩ := hne
  have hf := h.ista_fejer hc hd hg hgc hgl
  have hb : ∀ k, x k ∈ Metric.closedBall p (dist (x 0) p) :=
    fun k => (antitone_nat_of_succ_le (f := fun i => dist (x i) p) (hf p hp)) (Nat.zero_le k)
  obtain ⟨q, _, φ, hφ, ht⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  let C := max (M 0) (β * L) * ‖x 0 - p‖ ^ 2 / 2
  have ht' : Tendsto (fun n => C / (φ n : ℝ) + compositeValue f g p) atTop
      (𝓝 (compositeValue f g p)) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat C).comp hφ.tendsto_atTop).add_const
      (compositeValue f g p)
  have hclosed := lowerSemicontinuous_iff_isClosed_realEpigraph.mp
    (lowerSemicontinuous_compositeObjective hd.continuous hgl)
  have hq : compositeObjective f g q ≤ ↑(compositeValue f g p) := by
    apply hclosed.mem_of_tendsto (ht.prodMk_nhds ht')
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop 0)] with n hn
    change compositeObjective f g (x (φ n)) ≤ ↑(C / (φ n : ℝ) + compositeValue f g p)
    rw [compositeObjective_eq_coe_compositeValue hg (h.mem hg hgc hgl hn),
      EReal.coe_le_coe_iff, ← sub_le_iff_le_add]
    unfold C
    rw [div_div]
    exact h.ista_gap_le hc hd hlip hg hgc hgl hp hn
  rw [← compositeObjective_eq_coe_compositeValue hg hp.1] at hq
  have hmin := isMinOn_univ_iff.mp ((isMinOn_compositeObjective_iff hg).mpr hp)
  have hq' := (isMinOn_compositeObjective_iff hg).mp
    (isMinOn_univ_iff.mpr fun y => hq.trans (hmin y))
  exact ⟨q, hq', hf.tendsto_of_subseq hq' hφ ht⟩

end ProximalBacktracking

end Optimlib
