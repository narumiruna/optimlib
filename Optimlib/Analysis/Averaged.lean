/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Convergence
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Module

/-!
# Averaged mappings

A positive averaging weight strictly below one turns a nonexpansive mapping into
an iteration with square-summable increments whenever there is a fixed point.
Only the passage from bounded iterates to a convergent subsequence needs finite dimension.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {α : ℝ} {T : H → H} {p : H}

/-- The squared change in the output is bounded by its pairing with the input change. -/
def IsFirmlyNonexpansive (T : H → H) : Prop :=
  ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫

/-- A strict convex combination of the identity and a nonexpansive mapping. -/
structure IsAveraged (α : ℝ) (T : H → H) : Prop where
  pos : 0 < α
  lt_one : α < 1
  repr : ∃ R : H → H, LipschitzWith 1 R ∧ ∀ x, T x = (1 - α) • x + α • R x

theorem IsFirmlyNonexpansive.id_sub (h : IsFirmlyNonexpansive T) :
    IsFirmlyNonexpansive (fun x => x - T x) := by
  intro x y
  rw [show x - T x - (y - T y) = x - y - (T x - T y) by abel,
    inner_sub_left, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm]
  linarith only [h x y]

theorem isFirmlyNonexpansive_iff_reflection :
    IsFirmlyNonexpansive T ↔ LipschitzWith 1 (fun x => T x + T x - x) := by
  rw [IsFirmlyNonexpansive, lipschitzWith_iff_dist_le_mul]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  simp only [dist_eq_norm, NNReal.coe_one, one_mul]
  rw [show T x + T x - x - (T y + T y - y) = (2 : ℝ) • (T x - T y) - (x - y) by
        rw [two_smul]; abel,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real ((2 : ℝ) • _) _,
    real_inner_smul_left, norm_smul]
  norm_num
  constructor <;> intro h <;> linarith only [h]

theorem isFirmlyNonexpansive_iff_isAveraged :
    IsFirmlyNonexpansive T ↔ IsAveraged (1 / 2) T := by
  rw [isFirmlyNonexpansive_iff_reflection]
  constructor
  · exact fun h => ⟨by norm_num, by norm_num, _, h, fun x => by module⟩
  · rintro ⟨_, _, R, hR, he⟩
    convert hR using 1
    funext x
    rw [he]
    module

namespace IsAveraged

theorem lipschitz (h : IsAveraged α T) : LipschitzWith 1 T := by
  obtain ⟨R, hR, he⟩ := h.repr
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simp only [dist_eq_norm, NNReal.coe_one, one_mul, he, add_sub_add_comm, ← smul_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h.pos.le,
    Real.norm_of_nonneg (sub_nonneg.mpr h.lt_one.le)]
  have hxy : ‖R x - R y‖ ≤ ‖x - y‖ := by simpa using hR.norm_sub_le x y
  linarith only [mul_le_mul_of_nonneg_left hxy h.pos.le]

/-- Averaging pays for the squared increment by a decrease in squared distance. -/
theorem decrease (h : IsAveraged α T) (hp : T p = p) (x : H) :
    ‖T x - p‖ ^ 2 ≤ ‖x - p‖ ^ 2 - (1 - α) / α * ‖T x - x‖ ^ 2 := by
  obtain ⟨R, hR, he⟩ := h.repr
  have hr : R p = p := by
    apply smul_right_injective H h.pos.ne'
    rw [← add_right_inj ((1 - α) • p), ← he, hp]
    module
  have hle : ‖R x - p‖ ≤ ‖x - p‖ := by simpa [hr] using hR.norm_sub_le x p
  have hstep : T x - p = (x - p) + α • (R x - x) := by rw [he]; module
  have hdiff : T x - x = α • (R x - x) := by rw [he]; module
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
  rw [show R x - p = (x - p) + (R x - x) by abel, norm_add_sq_real] at hsq
  rw [hstep, hdiff, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg h.pos.le,
    div_mul_eq_mul_div, ← sub_nonneg, sub_right_comm]
  have ha := h.pos
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hsq ha.le]

theorem fejer (h : IsAveraged α T) (x : H) :
    FejerMonotone (fun n => T^[n] x) {p | T p = p} := by
  intro q hq i
  dsimp only
  rw [Function.iterate_succ_apply']
  simpa only [show T q = q from hq, NNReal.coe_one, one_mul] using h.lipschitz.dist_le_mul (T^[i] x) q

private theorem increment (h : IsAveraged α T) (hp : T p = p) (x : H) (i : ℕ) :
    ‖T^[i+1] x - T^[i] x‖ ^ 2 ≤
      α / (1 - α) * ‖T^[i] x - p‖ ^ 2 - α / (1 - α) * ‖T^[i+1] x - p‖ ^ 2 := by
  rw [Function.iterate_succ_apply', ← mul_sub, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr h.lt_one)]
  have hd := h.decrease hp (T^[i] x)
  rw [le_sub_comm, div_mul_eq_mul_div, div_le_iff₀ h.pos] at hd
  linarith only [hd]

theorem sum_increment_sq_le (h : IsAveraged α T) (hp : T p = p) (x : H) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖T^[i+1] x - T^[i] x‖ ^ 2 ≤ α / (1 - α) * ‖x - p‖ ^ 2 := by
  refine (sum_range_le_of_telescope (v := fun i => α / (1 - α) * ‖T^[i] x - p‖ ^ 2)
    fun i _ => h.increment hp x i).trans (sub_le_self _ ?_)
  exact mul_nonneg (div_nonneg h.pos.le (sub_nonneg.mpr h.lt_one.le)) (sq_nonneg _)

theorem summable_increment_sq (h : IsAveraged α T) (hp : T p = p) (x : H) :
    Summable (fun i : ℕ => ‖T^[i+1] x - T^[i] x‖ ^ 2) :=
  summable_of_sum_range_le (fun _ => sq_nonneg _) (h.sum_increment_sq_le hp x)

/-- Unlike a best-iterate bound this controls the last step itself. -/
theorem last_increment_sq_le (h : IsAveraged α T) (hp : T p = p) (x : H) {n : ℕ} (hn : 0 < n) :
    n * ‖T^[n] x - T^[n-1] x‖ ^ 2 ≤ α * ‖x - p‖ ^ 2 / (1 - α) := by
  have hm : Antitone (fun i : ℕ => ‖T^[i+1] x - T^[i] x‖ ^ 2) := by
    refine antitone_nat_of_succ_le fun i => ?_
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr ?_
    simpa only [Function.iterate_succ_apply', NNReal.coe_one, one_mul] using
      h.lipschitz.norm_sub_le (T^[i+1] x) (T^[i] x)
  have hsum := h.sum_increment_sq_le hp x n
  rw [← div_mul_eq_mul_div]
  refine le_trans ?_ hsum
  trans ∑ _i ∈ Finset.range n, ‖T^[n] x - T^[n-1] x‖ ^ 2
  · simp
  refine Finset.sum_le_sum fun i hi => ?_
  simpa [Nat.sub_add_cancel hn] using hm (show i ≤ n - 1 by have := Finset.mem_range.mp hi; omega)

theorem tendsto_increment (h : IsAveraged α T) (hp : T p = p) (x : H) :
    Tendsto (fun i : ℕ => T^[i+1] x - T^[i] x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    (h.summable_increment_sq hp x).tendsto_atTop_zero.sqrt

/-- Finite-dimensional norm convergence to a fixed point, not necessarily the witness `p`. -/
theorem exists_tendsto_iterate [FiniteDimensional ℝ H] (h : IsAveraged α T) (hp : T p = p)
    (x : H) : ∃ q, T q = q ∧ Tendsto (fun i : ℕ => T^[i] x) atTop (𝓝 q) := by
  have hfe := h.fejer x
  have hb : ∀ i : ℕ, T^[i] x ∈ Metric.closedBall p (dist x p) := by
    have hm : Antitone fun i : ℕ => dist (T^[i] x) p := antitone_nat_of_succ_le (hfe p hp)
    exact fun i => Metric.mem_closedBall.mpr (hm (Nat.zero_le i))
  obtain ⟨q, _, φ, hφ, hq⟩ := (isCompact_closedBall p (dist x p)).tendsto_subseq hb
  have he : T q = q := by
    apply sub_eq_zero.mp
    have ht := ((h.tendsto_increment hp x).comp hφ.tendsto_atTop)
    simp only [Function.comp_def, Function.iterate_succ_apply'] at ht
    exact tendsto_nhds_unique ((h.lipschitz.continuous.continuousAt.tendsto.comp hq).sub hq) ht
  exact ⟨q, he, hfe.tendsto_of_subseq he hφ hq⟩

end IsAveraged

theorem IsFirmlyNonexpansive.lipschitz (h : IsFirmlyNonexpansive T) : LipschitzWith 1 T :=
  (isFirmlyNonexpansive_iff_isAveraged.mp h).lipschitz

end Optimlib
