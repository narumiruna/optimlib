/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Convergence estimates for iterative methods

A scalar error can be a distance, an objective gap or a residual. A bound on one
of these quantities does not imply a bound on the others. Iterations start at `0`.
A history of `k` steps includes residuals at indices `0, …, k - 1`, but objective
values after the steps have indices `1, …, k`.

For a geometric step `e (i + 1) ≤ q * e i`, use Mathlib's `le_geom` to obtain
`e k ≤ q ^ k * e 0`. The finite bound needs only `0 ≤ q`, not `q < 1`.
-/

@[expose] public section

open Filter
open scoped Topology NNReal

namespace Optimlib

variable {e v : ℕ → ℝ} {k : ℕ} {b c C q ε r : ℝ}

/-! ## Telescoping decrease of a potential -/

/-- The total error over `k` steps is at most the decrease of the potential `v`. -/
theorem sum_range_le_of_telescope (hstep : ∀ i < k, e i ≤ v i - v (i + 1)) :
    ∑ i ∈ Finset.range k, e i ≤ v 0 - v k := by
  rw [← Finset.sum_range_sub' v k]
  exact Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)

/-- At least one of the first `k` residuals satisfies the average bound.
No monotonicity of the residuals is needed. -/
theorem exists_le_div_of_telescope (hk : 0 < k) (hv : b ≤ v k)
    (hstep : ∀ i < k, e i ≤ v i - v (i + 1)) :
    ∃ i < k, e i ≤ (v 0 - b) / k := by
  have hsum : ∑ i ∈ Finset.range k, e i ≤ ∑ _i ∈ Finset.range k, (v 0 - b) / k := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_pos.mpr hk).ne']
    exact (sum_range_le_of_telescope hstep).trans (sub_le_sub_left hv _)
  simpa only [Finset.mem_range] using
    Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr hk.ne') hsum

/-- For a nonincreasing objective gap charged to each step, the last gap at index `k`
satisfies the same bound as the average over indices `1, …, k`. -/
theorem le_div_of_telescope_of_antitone (hk : 0 < k) (hv : b ≤ v k) (he : Antitone e)
    (hstep : ∀ i < k, e (i + 1) ≤ v i - v (i + 1)) : e k ≤ (v 0 - b) / k := by
  obtain ⟨i, hi, h⟩ := exists_le_div_of_telescope (e := fun i => e (i + 1)) hk hv hstep
  exact (he (Nat.succ_le_of_lt hi)).trans h

/-- A lower bound on the potential forces all nonnegative residuals to tend to zero,
although the finite average bound need not hold at the last index. -/
theorem tendsto_zero_of_telescope (hv : ∀ i, b ≤ v i) (he : ∀ i, 0 ≤ e i)
    (hstep : ∀ i, e i ≤ v i - v (i + 1)) : Tendsto e atTop (𝓝 0) := by
  refine (summable_of_sum_range_le he (c := v 0 - b) fun k => ?_).tendsto_atTop_zero
  exact (sum_range_le_of_telescope fun i _ => hstep i).trans (sub_le_sub_left (hv k) _)

/-! ## Tolerance and limit from finite bounds -/

/-- Any positive step count `k ≥ C / ε` suffices for a bound of the form `C / k`. -/
theorem le_epsilon_of_le_div (hk : 0 < k) (hε : 0 < ε) (h : r ≤ C / k)
    (hcount : C / ε ≤ k) : r ≤ ε :=
  h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr ((div_le_iff₀' hε).mp hcount))

/-- A bound `C / k` at positive indices implies convergence for nonnegative errors.
No upper bound is required at index zero. -/
theorem tendsto_zero_of_le_div (he : ∀ i, 0 ≤ e i) (h : ∀ i > 0, e i ≤ C / i) :
    Tendsto e atTop (𝓝 0) :=
  squeeze_zero' (.of_forall he) ((eventually_gt_atTop 0).mono h)
    (tendsto_const_div_atTop_nhds_zero_nat C)

/-- A sufficient step count for a geometric bound with positive initial constant and
ratio. For `C = 0` or `q = 0`, use the finite bound directly instead of logarithms. -/
theorem le_epsilon_of_le_geometric (hq : 0 < q) (hq' : q < 1) (hC : 0 < C) (hε : 0 < ε)
    (h : r ≤ q ^ k * C) (hcount : Real.log (ε / C) / Real.log q ≤ k) : r ≤ ε := by
  refine h.trans ((le_div_iff₀ hC).mp ?_)
  exact (Real.pow_le_iff_le_log hq (div_pos hε hC)).mpr
    ((div_le_iff_of_neg (Real.log_neg hq hq')).mp hcount)

/-- A geometric bound with ratio in `[0, 1)` implies convergence to zero. -/
theorem tendsto_zero_of_le_geometric (hq : 0 ≤ q) (hq' : q < 1) (he : ∀ i, 0 ≤ e i)
    (h : ∀ i, e i ≤ q ^ i * C) : Tendsto e atTop (𝓝 0) := by
  refine squeeze_zero he h ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const C

/-! ## Reciprocal decrease -/

/-- Quadratic decrease implies the reciprocal step without division by the error. -/
theorem le_reciprocal_step_of_quadratic_decrease {a : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a)
    (h : r ≤ a - c * a ^ 2) : r ≤ a / (1 + c * a) := by
  have hle := h.trans (sub_le_self a (mul_nonneg hc (sq_nonneg a)))
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hle (mul_nonneg hc ha)]

/-- For positive errors, each reciprocal step increases the reciprocal by at least `c`.
The bound here also holds if any error, including the initial error, is zero. -/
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

/-- The simpler `c⁻¹ / k` estimate for positive indices is independent of the initial
error. Apply `le_epsilon_of_le_div` or `tendsto_zero_of_le_div` to this estimate. -/
theorem le_inv_div_of_reciprocal_step (hc : 0 < c) (he : ∀ i, 0 ≤ e i) (hk : 0 < k)
    (hstep : ∀ i < k, e (i + 1) ≤ e i / (1 + c * e i)) : e k ≤ c⁻¹ / k := by
  have h0 := he 0
  refine (le_div_of_reciprocal_step hc.le he k hstep).trans ?_
  rw [← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-! ## Convergence of iterates -/

/-- A sequence is Fejér monotone with respect to `S` if each step does not increase
the distance to any point of `S`. -/
def FejerMonotone {X : Type*} [PseudoMetricSpace X] (x : ℕ → X) (S : Set X) : Prop :=
  ∀ p ∈ S, ∀ i, dist (x (i + 1)) p ≤ dist (x i) p

/-- If a subsequence converges to a point of `S`, the entire Fejér monotone sequence
converges to that point. Membership of `p` witnesses that `S` is nonempty. -/
theorem FejerMonotone.tendsto_of_subseq {X : Type*} [PseudoMetricSpace X]
    {x : ℕ → X} {S : Set X} {p : X} {φ : ℕ → ℕ} (hx : FejerMonotone x S)
    (hp : p ∈ S) (hφ : StrictMono φ) (h : Tendsto (x ∘ φ) atTop (𝓝 p)) :
    Tendsto x atTop (𝓝 p) := by
  have ha : Antitone fun i => dist (x i) p := antitone_nat_of_succ_le (hx p hp)
  rw [tendsto_iff_dist_tendsto_zero, tendsto_iff_tendsto_subseq_of_antitone ha hφ.tendsto_atTop]
  exact tendsto_iff_dist_tendsto_zero.mp h

/-- A contraction on a nonempty complete metric space has a unique fixed point.
From every initial point, the distance to it decays at least geometrically. -/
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
