/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Jensen
public import Optimlib.Analysis.Convergence
public import Optimlib.Convex.Conjugate

@[expose] public section

open scoped RealInnerProductSpace
open Finset

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {f : H → ℝ} {x g : ℕ → H} {t R G : ℝ} {p : H} {N : ℕ}

/-- Subgradients of an everywhere finite objective, in real arithmetic. -/
theorem mem_convexSubdiff_coe_iff {u z : H} :
    u ∈ convexSubdiff (fun y => (f y : EReal)) z ↔ ∀ y, f z + ⟪u, y - z⟫ ≤ f y := by
  simp only [mem_convexSubdiff, EReal.coe_ne_top, EReal.coe_ne_bot, ne_eq,
    not_false_eq_true, true_and, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- A bounded subgradient selection suffices to construct an orbit, without uniqueness. -/
theorem exists_subgradient_orbit (a : H) (t : ℝ)
    (h : ∀ z, ∃ u ∈ convexSubdiff (fun y => (f y : EReal)) z, ‖u‖ ≤ G) :
    ∃ x g : ℕ → H, x 0 = a ∧ ∀ i, g i ∈ convexSubdiff (fun y => (f y : EReal)) (x i) ∧
      ‖g i‖ ≤ G ∧ x (i+1) = x i - t • g i := by
  choose u hu hG using h
  let step := fun z => z - t • u z
  let x := fun i => step^[i] a
  exact ⟨x, u ∘ x, rfl, fun i => ⟨hu _, hG _, Function.iterate_succ_apply' step i a⟩⟩

/-- Average of the `N` points at which subgradients are sampled, starting at index zero. -/
noncomputable def iterateAverage (x : ℕ → H) (N : ℕ) : H :=
  (N : ℝ)⁻¹ • ∑ i ∈ range N, x i

theorem map_iterateAverage_le (hf : ConvexOn ℝ Set.univ f) (hN : 0 < N) (x : ℕ → H) :
    N * f (iterateAverage x N) ≤ ∑ i ∈ range N, f (x i) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [← le_inv_mul_iff₀ hn]
  simpa only [iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
    hf.map_sum_le (t := range N) (p := x) (w := fun _ => (N : ℝ)⁻¹)
      (fun _ _ => by positivity) (by simp [nsmul_eq_mul, hn.ne']) (fun _ _ => Set.mem_univ _)

/-- The subgradient method with a constant step, compared with any point `p`. -/
theorem subgradient_average_le (hf : ConvexOn ℝ Set.univ f) (hN : 0 < N) (ht : 0 < t)
    (hr : ‖x 0 - p‖ ≤ R) (hg : ∀ i < N, g i ∈ convexSubdiff (fun y => (f y : EReal)) (x i))
    (hG : ∀ i < N, ‖g i‖ ≤ G) (hs : ∀ i < N, x (i + 1) = x i - t • g i) :
    f (iterateAverage x N) - f p ≤ (R ^ 2 + N * (t ^ 2 * G ^ 2)) / (2 * t * N) := by
  have hstep (i : ℕ) (hi : i < N) :
      2 * t * (f (x i) - f p) - t ^ 2 * G ^ 2 ≤ ‖x i - p‖ ^ 2 - ‖x (i + 1) - p‖ ^ 2 := by
    have h := mem_convexSubdiff_coe_iff.mp (hg i hi) p
    rw [← neg_sub (x i), inner_neg_right, real_inner_comm] at h
    rw [hs i hi, sub_right_comm, norm_sub_sq_real (x i - p), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hG i hi) 2)
      (sq_nonneg t)]
  have hsum := sum_range_le_of_telescope (v := fun i => ‖x i - p‖ ^ 2)
    (e := fun i => 2 * t * (f (x i) - f p) - t ^ 2 * G ^ 2) hstep
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_range,
    nsmul_eq_mul, nsmul_eq_mul] at hsum
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [hsum, pow_le_pow_left₀ (norm_nonneg _) hr 2, sq_nonneg ‖x N - p‖,
    mul_le_mul_of_nonneg_left (map_iterateAverage_le hf hN x) ht.le]

/-- With the horizon-dependent step the objective gap is at most `RG / √N`.
When `R` or `G` is zero, Lean's division by zero gives a stationary orbit. -/
theorem subgradient_average_rate (hf : ConvexOn ℝ Set.univ f) (hN : 0 < N)
    (hr : ‖x 0 - p‖ ≤ R) (hg : ∀ i < N, g i ∈ convexSubdiff (fun y => (f y : EReal)) (x i))
    (hG : ∀ i < N, ‖g i‖ ≤ G)
    (hs : ∀ i < N, x (i + 1) = x i - (R / (G * Real.sqrt N)) • g i) :
    f (iterateAverage x N) - f p ≤ R * G / Real.sqrt N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h : R = 0 ∨ G = 0
  · have hzero : R / (G * Real.sqrt N) = 0 := by rcases h with h | h <;> simp [h]
    have heq (i : ℕ) (hi : i ≤ N) : x i = x 0 := by
      induction i with
      | zero => rfl
      | succ i ih => simp [hs i hi, hzero, ih (Nat.le_of_succ_le hi)]
    have havg : iterateAverage x N = x 0 := by
      rw [iterateAverage, Finset.sum_congr rfl (fun i hi => heq i (mem_range.mp hi).le),
        sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn.ne',
        one_smul]
    rw [havg]
    rcases h with h | h
    · have hx : x 0 = p := sub_eq_zero.mp (norm_le_zero_iff.mp (hr.trans h.le))
      simp [h, hx]
    · have hg0 := mem_convexSubdiff_coe_iff.mp (hg 0 hN) p
      have hzero' := norm_le_zero_iff.mp ((hG 0 hN).trans h.le)
      simpa [h, hzero', sub_nonpos] using hg0
  · push Not at h
    have hR := lt_of_le_of_ne ((norm_nonneg _).trans hr) (Ne.symm h.1)
    have hG' := lt_of_le_of_ne ((norm_nonneg _).trans (hG 0 hN)) (Ne.symm h.2)
    refine (subgradient_average_le hf hN (by positivity) hr hg hG hs).trans_eq ?_
    have hsqrt := Real.sq_sqrt hn.le
    have hpos := Real.sqrt_pos.mpr hn
    field_simp
    rw [hsqrt]
    ring

end Optimlib
