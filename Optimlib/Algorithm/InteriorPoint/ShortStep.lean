/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.LinearProgram
public import Optimlib.Analysis.Convergence

/-!
# A feasible primal-dual short step for linear programs

The parameter `μ` is the average complementarity. We bound the sum of absolute
coordinate deviations by `μ / 4`, and take a full Newton step to the target
`ν = (1 - 1 / (8 n)) μ`. This conservative choice gives a geometric gap bound
from any point in the neighborhood. We do not assume a solver or an invariant
sequence, and do not address how to find the initial point.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι : Type*} [Fintype ι]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/-- The feasible one-norm neighborhood, with average complementarity `μ`. -/
structure LPNeighborhood (A : X →L[ℝ] Y) (b : Y) (c : X) (μ : ℝ) (z : LPPoint ι Y) : Prop
    extends LPStrictFeasible A b c z where
  card_pos : 0 < Fintype.card ι
  param_pos : 0 < μ
  sum_eq : ∑ i, z.x i * z.s i = Fintype.card ι * μ
  deviation : ∑ i, |z.x i * z.s i - μ| ≤ μ / 4

/-- Contraction factor for a problem with `n` variables. -/
noncomputable def lpShortRatio (n : ℕ) : ℝ := 1 - 1 / (8 * n)

variable {A : EuclideanSpace ℝ ι →L[ℝ] Y} {b : Y} {c : EuclideanSpace ℝ ι}
variable {μ : ℝ} {z d : LPPoint ι Y} {n : ℕ}

theorem lpShortRatio_lower (hn : 0 < n) : 7 / 8 ≤ lpShortRatio n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [lpShortRatio, le_sub_comm, div_le_iff₀ (by positivity)]
  linarith

theorem lpShortRatio_pos (hn : 0 < n) : 0 < lpShortRatio n :=
  lt_of_lt_of_le (by norm_num) (lpShortRatio_lower hn)

theorem lpShortRatio_lt_one (hn : 0 < n) : lpShortRatio n < 1 :=
  sub_lt_self _ (by positivity)

theorem LPCentral.neighborhood (h : LPCentral A b c μ z) : LPNeighborhood A b c μ z := by
  refine ⟨h.toLPStrictFeasible, h.card_pos, h.param_pos, h.gap_eq_sum.symm.trans h.gap_eq, ?_⟩
  simpa only [h.product, sub_self, abs_zero, Finset.sum_const_zero] using
    (div_nonneg h.param_pos.le (by norm_num : (0 : ℝ) ≤ 4))

theorem LPNeighborhood.gap_eq (h : LPNeighborhood A b c μ z) :
    ⟪c, z.x⟫ - ⟪b, z.y⟫ = Fintype.card ι * μ := h.gap_eq_sum.trans h.sum_eq

/-- Full affine update of all three variables. -/
noncomputable def LPPoint.shift (z d : LPPoint ι Y) : LPPoint ι Y :=
  ⟨z.x + d.x, z.y + d.y, z.s + d.s⟩

/-- After a Newton step, only the second-order product remains in the residual. -/
theorem LPNewtonDirection.product_shift {ν : ℝ} (hd : LPNewtonDirection A z ν d) (i : ι) :
    (z.shift d).x i * (z.shift d).s i = ν + d.x i * d.s i := by
  change (z.x i + d.x i) * (z.s i + d.s i) = _
  linarith only [hd.linearized i]

private theorem lp_residual_bound (h : LPNeighborhood A b c μ z) :
    ∑ i, |lpShortRatio (Fintype.card ι) * μ - z.x i * z.s i| ≤ 3 * μ / 8 := by
  let ν := lpShortRatio (Fintype.card ι) * μ
  have hν : ν ≤ μ := mul_le_of_le_one_left h.param_pos.le (lpShortRatio_lt_one h.card_pos).le
  have he : (Fintype.card ι : ℝ) * (μ - ν) = μ / 8 := by
    have hn := h.card_pos
    dsimp [ν, lpShortRatio]
    field_simp
    ring
  calc
    _ ≤ ∑ i, (μ - ν + |z.x i * z.s i - μ|) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simpa only [abs_sub_comm ν μ, abs_of_nonneg (sub_nonneg.mpr hν),
        abs_sub_comm μ (z.x i * z.s i)] using abs_sub_le ν μ (z.x i * z.s i)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he]
      linarith only [h.deviation]

/-- The square `(s u - x v)²` bounds the positive part of the correction `u v`.
The signed term on the right cancels when summed over the coordinates. -/
private theorem lp_correction_bound {x s u v r : ℝ} (hx : 0 < x) (hs : 0 < s)
    (he : s * u + x * v = r) (hr : |r| ≤ x * s) : |u * v| ≤ |r| / 2 - u * v := by
  have hsq : r ^ 2 ≤ x * s * |r| := by
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)
  have hup : 4 * (u * v) ≤ |r| := by
    apply le_of_mul_le_mul_left _ (mul_pos hx hs)
    rw [← he] at hsq ⊢
    nlinarith only [sq_nonneg (s * u - x * v), hsq]
  exact abs_le.mpr ⟨by linarith only [abs_nonneg r], by linarith only [hup]⟩

private theorem lp_positive_shift {x s u v ν : ℝ} (hx : 0 < x) (hs : 0 < s) (hν : 0 < ν)
    (he : s * u + x * v = ν - x * s) (hp : 0 < (x + u) * (s + v)) :
    0 < x + u ∧ 0 < s + v := by
  rcases mul_pos_iff.mp hp with h | ⟨hu, hv⟩
  · exact h
  · linarith only [he, hν, mul_pos hx hs, mul_neg_of_pos_of_neg hs hu, mul_neg_of_pos_of_neg hx hv]

/-- A full Newton solve at the smaller target preserves strict feasibility and
returns to the same relative neighborhood. -/
theorem LPNeighborhood.shift (h : LPNeighborhood A b c μ z)
    (hd : LPNewtonDirection A z (lpShortRatio (Fintype.card ι) * μ) d) :
    LPNeighborhood A b c (lpShortRatio (Fintype.card ι) * μ) (z.shift d) := by
  let ν := lpShortRatio (Fintype.card ι) * μ
  have hν : 0 < ν := mul_pos (lpShortRatio_pos h.card_pos) h.param_pos
  have hres := lp_residual_bound h
  have hcor (i : ι) : |d.x i * d.s i| ≤ |ν - z.x i * z.s i| / 2 - d.x i * d.s i := by
    apply lp_correction_bound (h.x_pos i) (h.s_pos i) (hd.linearized i)
    have hi : |z.x i * z.s i - μ| ≤ μ / 4 :=
      (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h.deviation
    have hr : |ν - z.x i * z.s i| ≤ 3 * μ / 8 :=
      (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hres
    linarith only [(abs_le.mp hi).1, hr, h.param_pos]
  have hdev : ∑ i, |d.x i * d.s i| ≤ ν / 4 := by
    refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hcor i)).trans ?_
    rw [Finset.sum_sub_distrib, hd.orthogonal, sub_zero, ← Finset.sum_div]
    have hl : 7 / 8 * μ ≤ ν := mul_le_mul_of_nonneg_right (lpShortRatio_lower h.card_pos)
      h.param_pos.le
    linarith only [hl, hres, h.param_pos]
  have hpos (i : ι) : 0 < (z.shift d).x i ∧ 0 < (z.shift d).s i := by
    apply lp_positive_shift (h.x_pos i) (h.s_pos i) hν (hd.linearized i)
    change 0 < (z.shift d).x i * (z.shift d).s i
    rw [hd.product_shift]
    have hi : |d.x i * d.s i| ≤ ν / 4 :=
      (Finset.single_le_sum (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hdev
    linarith only [(abs_le.mp hi).1, hν]
  refine ⟨⟨?_, ?_, fun i => (hpos i).1, fun i => (hpos i).2⟩, h.card_pos, hν, ?_, ?_⟩
  · rw [LPPoint.shift, map_add, h.primal, hd.primal, add_zero]
  · change z.s + d.s = c - A.adjoint (z.y + d.y)
    rw [h.slack, map_add, eq_neg_of_add_eq_zero_right hd.dual]
    abel
  · simp only [hd.product_shift, Finset.sum_add_distrib, hd.orthogonal, add_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · simpa only [hd.product_shift, add_sub_cancel_left] using hdev

/-! ## Iteration from a feasible start -/

/-- The short-step direction. The choice is unique in the neighborhood for surjective `A`. -/
noncomputable def lpShortDirection (A : X →L[ℝ] Y) (μ : ℝ) (z : LPPoint ι Y) : LPPoint ι Y :=
  letI : Nonempty (LPPoint ι Y) := ⟨z⟩
  Classical.epsilon (LPNewtonDirection A z (lpShortRatio (Fintype.card ι) * μ))

/-- Take the full step to the linearized target. -/
noncomputable def lpShortStep (A : X →L[ℝ] Y) (μ : ℝ) (z : LPPoint ι Y) : LPPoint ι Y :=
  z.shift (lpShortDirection A μ z)

/-- At iteration `k` the current parameter is `q ^ k * μ`, with `μ` the initial value. -/
noncomputable def lpShortIterate (A : X →L[ℝ] Y) (μ : ℝ) (z : LPPoint ι Y) : ℕ → LPPoint ι Y
  | 0 => z
  | k + 1 => lpShortStep A (lpShortRatio (Fintype.card ι) ^ k * μ) (lpShortIterate A μ z k)

/-- Objective difference for an LP triple. -/
noncomputable def LPPoint.gap (z : LPPoint ι Y) (b : Y) (c : X) : ℝ := ⟪c, z.x⟫ - ⟪b, z.y⟫

namespace LPNeighborhood

variable (h : LPNeighborhood A b c μ z) (hA : Function.Surjective A)
include h hA

theorem direction : LPNewtonDirection A z (lpShortRatio (Fintype.card ι) * μ)
    (lpShortDirection A μ z) := by
  let : Nonempty (LPPoint ι Y) := ⟨z⟩
  exact Classical.epsilon_spec (existsUnique_lpNewtonDirection hA h.x_pos h.s_pos _).exists

/-- Evaluate a step by exhibiting a solution of the linear system. -/
theorem step_eq (hd : LPNewtonDirection A z (lpShortRatio (Fintype.card ι) * μ) d) :
    lpShortStep A μ z = z.shift d := by
  rw [lpShortStep, (existsUnique_lpNewtonDirection hA h.x_pos h.s_pos _).unique (h.direction hA) hd]

theorem step : LPNeighborhood A b c (lpShortRatio (Fintype.card ι) * μ) (lpShortStep A μ z) :=
  h.shift (h.direction hA)

/-- All iterates remain strictly feasible and in the neighborhood. -/
theorem iterate (k : ℕ) : LPNeighborhood A b c (lpShortRatio (Fintype.card ι) ^ k * μ)
    (lpShortIterate A μ z k) := by
  induction k with
  | zero => simpa [lpShortIterate] using h
  | succ k ih => rw [lpShortIterate, pow_succ', mul_assoc]; exact ih.step hA

/-- Exact geometric gap at every step, including the initial point. -/
theorem gap_iterate (k : ℕ) : (lpShortIterate A μ z k).gap b c =
    lpShortRatio (Fintype.card ι) ^ k * (Fintype.card ι * μ) := by
  rw [LPPoint.gap, (h.iterate hA k).gap_eq]
  ring

theorem tendsto_gap : Tendsto (fun k => (lpShortIterate A μ z k).gap b c) atTop (𝓝 0) := by
  simp_rw [h.gap_iterate hA]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (lpShortRatio_pos h.card_pos).le
    (lpShortRatio_lt_one h.card_pos)).mul_const (Fintype.card ι * μ)

/-- The ceiling is zero when the initial gap already meets the positive tolerance. -/
theorem gap_le_epsilon {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : ⌈Real.log (ε / (Fintype.card ι * μ)) / Real.log (lpShortRatio (Fintype.card ι))⌉₊ ≤ k) :
    (lpShortIterate A μ z k).gap b c ≤ ε :=
  le_epsilon_of_le_geometric (lpShortRatio_pos h.card_pos) (lpShortRatio_lt_one h.card_pos)
    (mul_pos (Nat.cast_pos.mpr h.card_pos) h.param_pos) hε (h.gap_iterate hA k).le
    (Nat.ceil_le.mp hk)

end LPNeighborhood

end Optimlib
