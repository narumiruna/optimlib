/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Optimlib

variable {e v : ℕ → ℝ} {k : ℕ} {b c C q ε r : ℝ}

theorem sum_range_le_of_telescope (hstep : ∀ i < k, e i ≤ v i - v (i + 1)) :
    ∑ i ∈ Finset.range k, e i ≤ v 0 - v k := by
  rw [← Finset.sum_range_sub' v k]
  exact Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)

theorem exists_le_div_of_telescope (hk : 0 < k) (hv : b ≤ v k)
    (hstep : ∀ i < k, e i ≤ v i - v (i + 1)) :
    ∃ i < k, e i ≤ (v 0 - b) / k := by
  have hsum : ∑ i ∈ Finset.range k, e i ≤ ∑ _i ∈ Finset.range k, (v 0 - b) / k := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne']
    exact (sum_range_le_of_telescope hstep).trans (sub_le_sub_left hv _)
  simpa only [Finset.mem_range] using
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hk.ne') hsum

theorem le_div_of_telescope_of_antitone (hk : 0 < k) (hv : b ≤ v k) (he : Antitone e)
    (hstep : ∀ i < k, e (i + 1) ≤ v i - v (i + 1)) : e k ≤ (v 0 - b) / k := by
  obtain ⟨i, hi, h⟩ := exists_le_div_of_telescope (e := fun i => e (i + 1)) hk hv hstep
  exact (he (Nat.succ_le_of_lt hi)).trans h

theorem tendsto_zero_of_telescope (hv : ∀ i, b ≤ v i) (he : ∀ i, 0 ≤ e i)
    (hstep : ∀ i, e i ≤ v i - v (i + 1)) : Tendsto e atTop (𝓝 0) := by
  refine (summable_of_sum_range_le he (c := v 0 - b) fun k => ?_).tendsto_atTop_zero
  exact (sum_range_le_of_telescope fun i _ => hstep i).trans (sub_le_sub_left (hv k) _)

theorem le_epsilon_of_le_div (hk : 0 < k) (hε : 0 < ε) (h : r ≤ C / k)
    (hcount : C / ε ≤ k) : r ≤ ε :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr ((div_le_iff₀' hε).mp hcount))

theorem tendsto_zero_of_le_div (he : ∀ i, 0 ≤ e i) (h : ∀ i > 0, e i ≤ C / i) :
    Tendsto e atTop (𝓝 0) :=
  squeeze_zero' (.of_forall he) ((eventually_gt_atTop 0).mono h)
    (tendsto_const_div_atTop_nhds_zero_nat C)

theorem le_epsilon_of_le_geometric (hq : 0 < q) (hq' : q < 1) (hC : 0 < C) (hε : 0 < ε)
    (h : r ≤ q ^ k * C) (hcount : Real.log (ε / C) / Real.log q ≤ k) : r ≤ ε := by
  refine h.trans ((le_div_iff₀ hC).mp ?_)
  exact (Real.pow_le_iff_le_log hq (div_pos hε hC)).mpr
    ((div_le_iff_of_neg (Real.log_neg hq hq')).mp hcount)

theorem tendsto_zero_of_le_geometric (hq : 0 ≤ q) (hq' : q < 1) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, e i ≤ q ^ i * C) : Tendsto e atTop (𝓝 0) := by
  refine squeeze_zero he h ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const C

theorem le_reciprocal_step_of_quadratic_decrease {a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : r ≤ a - c * a ^ 2) : r ≤ a / (1 + c * a) := by
  have hle := h.trans (sub_le_self a (mul_nonneg hc (sq_nonneg a)))
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hc ha)]

theorem le_div_of_reciprocal_step (hc : 0 ≤ c) (he : ∀ i, 0 ≤ e i) (k : ℕ)
    (hstep : ∀ i < k, e (i + 1) ≤ e i / (1 + c * e i)) :
    e k ≤ e 0 / (1 + k * c * e 0) := by
  have h0 := he 0
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := he k
    have hprev := (le_div_iff₀ (by positivity)).mp (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    refine (hstep k (Nat.lt_succ_self k)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_succ]
    linarith

theorem le_inv_div_of_reciprocal_step (hc : 0 < c) (he : ∀ i, 0 ≤ e i) (hk : 0 < k)
    (hstep : ∀ i < k, e (i + 1) ≤ e i / (1 + c * e i)) : e k ≤ c⁻¹ / k := by
  have h0 := he 0
  refine (le_div_of_reciprocal_step hc.le he k hstep).trans ?_
  rw [← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

def FejerMonotone {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (S : Set X) : Prop :=
  ∀ p ∈ S, ∀ i, dist (x (i + 1)) p ≤ dist (x i) p

theorem FejerMonotone.tendsto_of_subseq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {S : Set X} {p : X} {φ : ℕ → ℕ} (hx : FejerMonotone x S)
    (hp : p ∈ S) (hφ : StrictMono φ) (h : Tendsto (x ∘ φ) atTop (𝓝 p)) :
    Tendsto x atTop (𝓝 p) := by
  have ha : Antitone fun i => dist (x i) p := antitone_nat_of_succ_le (hx p hp)
  rw [tendsto_iff_dist_tendsto_zero, tendsto_iff_tendsto_subseq_of_antitone ha hφ.tendsto_atTop]
  exact tendsto_iff_dist_tendsto_zero.mp h

theorem exists_unique_fixedPoint_of_contracting {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {f : X → X} {K : ℝ≥0} (hf : ContractingWith K f) :
    ∃ p, Function.IsFixedPt f p ∧ (∀ y, Function.IsFixedPt f y → y = p) ∧
      ∀ x, (∀ k : ℕ, dist (f^[k] x) p ≤ (K : ℝ) ^ k * dist x p) ∧
        Tendsto (fun k => f^[k] x) atTop (𝓝 p) := by
  refine ⟨_, hf.fixedPoint_isFixedPt, fun _ => hf.fixedPoint_unique, fun x =>
    ⟨fun k => ?_, hf.tendsto_iterate_fixedPoint x⟩⟩
  simpa only [(hf.fixedPoint_isFixedPt.iterate k).eq, NNReal.coe_pow] using
    (hf.toLipschitzWith.iterate k).dist_le_mul x (ContractingWith.fixedPoint f hf)

end Optimlib
