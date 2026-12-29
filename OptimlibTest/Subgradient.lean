/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

namespace Optimlib.Examples

private theorem convex_abs_real : ConvexOn ℝ Set.univ (fun x : ℝ => |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
  simp only [smul_eq_mul]
  simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using abs_add_le (a * x) (b * y)

theorem abs_subgradient_average :
    let x : ℕ → ℝ := fun i => (-1) ^ i
    (∀ i < 2, x i ∈ convexSubdiff (fun y : ℝ => ↑|y|) (x i)) ∧
    (∀ i < 2, x (i+1) = x i - (2 : ℝ) • x i) ∧
    |iterateAverage x 2| ≤ (1 ^ 2 + (2 : ℝ) * (2 ^ 2 * 1 ^ 2)) / (2 * 2 * 2) ∧
    |iterateAverage x 2| < |x 1| ∧ |iterateAverage x 2| < |x 2| := by
  intro x
  have hg : ∀ i < 2, x i ∈ convexSubdiff (fun y : ℝ => ↑|y|) (x i) := by
    intro i hi
    rw [mem_convexSubdiff_coe_iff]
    intro y
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [Real.inner_apply, x] <;>
      linarith [le_abs_self y, neg_le_abs y]
  have hs (i : ℕ) (_hi : i < 2) : x (i+1) = x i - (2 : ℝ) • x i := by
    simp only [x, pow_succ, smul_eq_mul]
    ring
  have hbound := subgradient_average_le convex_abs_real (by decide : 0 < 2) (by norm_num : (0:ℝ)<2)
    (p := 0) (R := 1) (G := 1) (x := x) (by norm_num [x]) hg
    (fun i _ => by simp [x]) hs
  refine ⟨hg, hs, by simpa only [abs_zero, sub_zero, Nat.cast_ofNat] using hbound, ?_⟩
  norm_num [iterateAverage, Finset.sum_range_succ, x]

theorem abs_subgradient_rate_one :
    let x : ℕ → ℝ := fun i => if i = 0 then 1 else 0
    |iterateAverage x 1| - |(0 : ℝ)| ≤ 1 * 1 / Real.sqrt 1 ∧
      |iterateAverage x 1| = 1 ∧ x 1 = 0 := by
  intro x
  refine ⟨?_, by norm_num [iterateAverage, x]⟩
  have h := subgradient_average_rate convex_abs_real (by decide : 0 < 1)
    (x := x) (g := fun _ => 1) (p := 0) (R := 1) (G := 1)
    (by norm_num [x]) (fun i hi => ?_) (fun _ _ => by simp) (fun i hi => ?_)
  · simpa using h
  · rw [mem_convexSubdiff_coe_iff, Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)]
    intro y
    norm_num [x, Real.inner_apply]
    linarith [le_abs_self y]
  · have he : i = 0 := by omega
    norm_num [x, he]

theorem subgradient_zero_radius (N : ℕ) (hn : 0 < N) :
    |iterateAverage (fun _ => (0 : ℝ)) N| ≤ 0 := by
  have h := subgradient_average_rate convex_abs_real hn (p := 0) (R := 0) (G := 1)
    (x := fun _ => 0) (g := fun _ => 1) (by simp)
    (fun _ _ => by simpa [mem_convexSubdiff_coe_iff, Real.inner_apply] using
      (show ∀ x : ℝ, x ≤ |x| from le_abs_self)) (fun _ _ => by simp) (fun _ _ => by simp)
  simpa using h

theorem subgradient_zero_bound (a : ℝ) (N : ℕ) (hn : 0 < N) :
    let f : ℝ → ℝ := fun _ => 3
    f (iterateAverage (fun _ => a) N) - f 0 ≤ (‖a‖ * 0) / Real.sqrt N := by
  intro f
  exact subgradient_average_rate (convexOn_const 3 convex_univ) hn (p := 0) (x := fun _ => a)
    (g := fun _ => 0) (by simp) (fun _ _ => by simp [f, mem_convexSubdiff_coe_iff])
    (fun _ _ => by simp) (fun _ _ => by simp)

theorem abs_lipschitz_orbit (N : ℕ) (hN : 0 < N) :
    ∃ x g : ℕ → ℝ, x 0 = 2 ∧
      (∀ i, g i ∈ convexSubdiff (fun y : ℝ => ↑|y|) (x i) ∧
        |g i| ≤ 1 ∧ x (i + 1) = x i - 2 / Real.sqrt N * g i) ∧
      |iterateAverage x N| ≤ 2 / Real.sqrt N := by
  simpa [Real.norm_eq_abs] using exists_subgradient_average_rate_of_lipschitzWith
    (a := 2) (p := 0) (R := 2) convex_abs_real LipschitzWith.id.norm hN (by norm_num)

theorem lipschitz_zero_steps (N : ℕ) (hN : 0 < N) (a : ℝ) :
    (∃ x : ℕ → ℝ, x 0 = a ∧ (∀ i, x (i+1) = x i) ∧ |iterateAverage x N| ≤ |a|) ∧
    (∃ x : ℕ → ℝ, x 0 = a ∧ ∀ i, x (i+1) = x i) := by
  obtain ⟨x, _, hx, hs, hb⟩ := exists_subgradient_average_rate_of_lipschitzWith
    (a := a) (p := a) (R := 0) convex_abs_real LipschitzWith.id.norm hN (by simp)
  obtain ⟨y, _, hy, ht, _⟩ := exists_subgradient_average_rate_of_lipschitzWith
    (a := a) (p := 0) (R := ‖a‖) (convexOn_const (3 : ℝ) convex_univ)
    (LipschitzWith.const _) hN (by simp)
  exact ⟨⟨x, hx, fun i => by simpa using (hs i).2.2, by simpa [sub_nonpos] using hb⟩,
    ⟨y, hy, fun i => by simpa using (ht i).2.2⟩⟩

end Optimlib.Examples

#print axioms Optimlib.exists_subgradient_average_rate_of_lipschitzWith
#print axioms Optimlib.Examples.abs_lipschitz_orbit
#print axioms Optimlib.Examples.lipschitz_zero_steps

#print axioms Optimlib.mem_convexSubdiff_coe_iff
#print axioms Optimlib.exists_subgradient_orbit
#print axioms Optimlib.iterateAverage
#print axioms Optimlib.map_iterateAverage_le
#print axioms Optimlib.subgradient_average_le
#print axioms Optimlib.subgradient_average_rate
#print axioms Optimlib.Examples.abs_subgradient_average
#print axioms Optimlib.Examples.abs_subgradient_rate_one
#print axioms Optimlib.Examples.subgradient_zero_radius
#print axioms Optimlib.Examples.subgradient_zero_bound
