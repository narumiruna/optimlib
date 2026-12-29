/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.Subgradient
public import Optimlib.Analysis.FiniteSampling
public import Optimlib.Problem.NearestPoint

/-!
# Projected stochastic subgradient method on finite histories

`x k` is determined before draw `k`; `g k` can also use that draw. Only its conditional
mean must support the objective on the feasible set. The second-moment hypothesis is
conditional too. The bounds concern the expected gap at the average of the first `N`
query points, not the last iterate, and make no almost-sure convergence claim.
-/

@[expose] public section

set_option autoImplicit false

open Finset
open scoped BigOperators RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {S : Set H} {f : H → ℝ} {t R G : ℝ} {a b p : H} {N : ℕ}

/-- A projected update gives this distance inequality before taking any expectations.
The direction need not itself be a subgradient. -/
theorem projectedSubgradient_distance_le (hc : Convex ℝ S) (hp : p ∈ S) {u : H}
    (hs : b ∈ minimizers (halfSquaredDist (a - t • u)) S) :
    2 * t * ⟪u, a - p⟫ - t ^ 2 * ‖u‖ ^ 2 ≤ ‖a - p‖ ^ 2 - ‖b - p‖ ^ 2 := by
  have hvi := ((mem_minimizers_halfSquaredDist_iff hc _ _).mp hs).2 p hp
  have h : ‖b - p‖ ^ 2 ≤ ‖a - t • u - p‖ ^ 2 := by
    rw [norm_sub_rev b p, norm_sub_rev _ p, ← sub_add_sub_cancel p b (a - t • u),
      norm_add_sq_real, real_inner_comm]
    linarith only [hvi, sq_nonneg ‖b - (a - t • u)‖]
  rw [sub_right_comm, norm_sub_sq_real (a - p), real_inner_smul_right, real_inner_comm,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h
  linarith only [h]

variable {ι : Type*} [Fintype ι]

/-- A finite projected run with start `a`, step `t` and conditional second moments at
most `G²`. The history has exactly `N` independent uniform draws from `ι`. -/
structure IsStochasticSubgradient (f : H → ℝ) (S : Set H) (a : H) (t G : ℝ)
    (x : ℕ → (Fin N → ι) → H) (g : Fin N → (Fin N → ι) → H) : Prop where
  initial_mem : a ∈ S
  initial : ∀ ω, x 0 ω = a
  adapted : ∀ k ≤ N, PrefixAdapted k (x k)
  observed : ∀ i, PrefixAdapted (i.val + 1) (g i)
  support : ∀ i ω, ∀ y ∈ S, f (x i.val ω) + ⟪resampleMean i (g i) ω, y - x i.val ω⟫ ≤ f y
  moment : ∀ i ω, resampleMean i (fun η => ‖g i η‖ ^ 2) ω ≤ G ^ 2
  step : ∀ i ω, x (i.val + 1) ω ∈ minimizers (halfSquaredDist (x i.val ω - t • g i ω)) S

namespace IsStochasticSubgradient

variable {x : ℕ → (Fin N → ι) → H} {g : Fin N → (Fin N → ι) → H}
variable (h : IsStochasticSubgradient f S a t G x g)
include h

theorem mem {k : ℕ} (hk : k ≤ N) (ω : Fin N → ι) : x k ω ∈ S := by
  cases k with
  | zero => exact (h.initial ω).symm ▸ h.initial_mem
  | succ k => exact (h.step ⟨k, hk⟩ ω).1

/-- The random average is feasible for every history. -/
theorem average_mem (hc : Convex ℝ S) (hN : 0 < N) (ω : Fin N → ι) :
    iterateAverage (fun k => x k ω) N ∈ S := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  rw [iterateAverage, Finset.smul_sum]
  exact hc.sum_mem (fun _ _ => by positivity) (by simp [nsmul_eq_mul, hn.ne'])
    (fun _ hk => h.mem (mem_range.mp hk).le ω)

variable [Nonempty ι]

/-- Conditional progress at each prefix, obtained by averaging the pointwise distance
inequality only over the fresh draw. -/
theorem conditional_step_le (hc : Convex ℝ S) (ht : 0 ≤ t) (hp : p ∈ S)
    (i : Fin N) (ω : Fin N → ι) :
    2 * t * (f (x i.val ω) - f p) - t ^ 2 * G ^ 2 ≤ ‖x i.val ω - p‖ ^ 2 -
      resampleMean i (fun η => ‖x (i.val + 1) η - p‖ ^ 2) ω := by
  have hpoint := expect_le_expect (s := univ) fun j _ =>
    projectedSubgradient_distance_le hc hp (h.step i (Function.update ω i j))
  simp only [(h.adapted i.val i.isLt.le).update, expect_sub_distrib, ← mul_expect,
    Fintype.expect_const] at hpoint
  have hs := h.support i ω p hp
  rw [← neg_sub (x i.val ω), inner_neg_right, resampleMean, uniformMean_inner] at hs
  have hm := h.moment i ω
  rw [resampleMean_real] at hm ⊢
  refine le_trans (sub_le_sub (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (mul_le_mul_of_nonneg_left hm (sq_nonneg t))) hpoint
  linarith only [hs]

/-- The tower identity turns conditional progress into a telescoping potential. -/
theorem expected_step_le (hc : Convex ℝ S) (ht : 0 ≤ t) (hp : p ∈ S) (i : Fin N) :
    2 * t * ((𝔼 ω, f (x i.val ω)) - f p) - t ^ 2 * G ^ 2 ≤
      (𝔼 ω, ‖x i.val ω - p‖ ^ 2) - 𝔼 ω, ‖x (i.val + 1) ω - p‖ ^ 2 := by
  have hs := expect_le_expect (s := univ) fun ω _ => h.conditional_step_le hc ht hp i ω
  simpa only [expect_sub_distrib, ← mul_expect, Fintype.expect_const, expect_resampleMean] using hs

/-- A finite expected gap bound for the average at any positive constant step.
The comparator can be any feasible point. -/
theorem average_le (hf : ConvexOn ℝ S f) (hN : 0 < N) (ht : 0 < t)
    (hp : p ∈ S) (hr : ‖a - p‖ ≤ R) :
    (𝔼 ω, (f (iterateAverage (fun k => x k ω) N) - f p)) ≤
      (R ^ 2 + N * (t ^ 2 * G ^ 2)) / (2 * t * N) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hj (ω : Fin N → ι) :
      N * f (iterateAverage (fun k => x k ω) N) ≤ ∑ k ∈ range N, f (x k ω) := by
    rw [← le_inv_mul_iff₀ hn]
    simpa only [iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      hf.map_sum_le (t := range N) (p := fun k => x k ω) (w := fun _ => (N : ℝ)⁻¹)
        (fun _ _ => by positivity) (by simp [nsmul_eq_mul, hn.ne'])
        (fun _ hk => h.mem (mem_range.mp hk).le ω)
  have havg := expect_le_expect (s := univ) fun ω _ => hj ω
  rw [← mul_expect, expect_sum_comm] at havg
  have hsum := sum_range_le_of_telescope (v := fun k => 𝔼 ω, ‖x k ω - p‖ ^ 2)
    (e := fun k => 2 * t * ((𝔼 ω, f (x k ω)) - f p) - t ^ 2 * G ^ 2)
    (fun k hk => h.expected_step_le hf.1 ht.le hp ⟨k, hk⟩)
  simp only [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, h.initial,
    Fintype.expect_const] at hsum
  rw [expect_sub_distrib, Fintype.expect_const, le_div_iff₀ (by positivity)]
  have hlast : 0 ≤ 𝔼 ω, ‖x N ω - p‖ ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  linarith only [hsum, pow_le_pow_left₀ (norm_nonneg _) hr 2, hlast,
    mul_le_mul_of_nonneg_left havg ht.le]

omit [Nonempty ι] in
/-- In particular the expected gap to a solution is nonnegative. -/
theorem average_nonneg (hc : Convex ℝ S) (hN : 0 < N) (hp : p ∈ minimizers f S) :
    0 ≤ 𝔼 ω, (f (iterateAverage (fun k => x k ω) N) - f p) :=
  expect_nonneg fun ω _ => sub_nonneg.mpr (hp.2 (h.average_mem hc hN ω))

omit [Nonempty ι] in
private theorem average_of_zero_step (ht : t = 0) (hN : 0 < N) (ω : Fin N → ι) :
    iterateAverage (fun k => x k ω) N = a := by
  have heq (k : ℕ) (hk : k ≤ N) : x k ω = a := by
    induction k with
    | zero => exact h.initial ω
    | succ k ih =>
      have hs := (h.step ⟨k, hk⟩ ω).2 (h.mem (Nat.le_of_succ_le hk) ω)
      simp [ht, halfSquaredDist] at hs
      have hz : ‖x (k + 1) ω - x k ω‖ ^ 2 = 0 := by
        linarith only [hs, sq_nonneg ‖x (k + 1) ω - x k ω‖]
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).trans
        (ih (Nat.le_of_succ_le hk))
  rw [iterateAverage, sum_congr rfl (fun k hk => heq k (mem_range.mp hk).le),
    sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul]

end IsStochasticSubgradient

variable {x : ℕ → (Fin N → ι) → H} {g : Fin N → (Fin N → ι) → H}

/-- With step `R / (G √N)`, the expected gap to a minimizer is at most `RG / √N`.
If either bound vanishes the step is zero and the starting point is already optimal. -/
theorem IsStochasticSubgradient.average_rate [Nonempty ι]
    (h : IsStochasticSubgradient f S a (R / (G * Real.sqrt N)) G x g)
    (hf : ConvexOn ℝ S f) (hN : 0 < N) (hp : p ∈ minimizers f S) (hr : ‖a - p‖ ≤ R)
    (hG : 0 ≤ G) :
    (𝔼 ω, (f (iterateAverage (fun k => x k ω) N) - f p)) ≤ R * G / Real.sqrt N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases hz : R = 0 ∨ G = 0
  · have ht : R / (G * Real.sqrt N) = 0 := by rcases hz with hz | hz <;> simp [hz]
    simp only [h.average_of_zero_step ht hN, Fintype.expect_const]
    rcases hz with hz | hz
    · have ha := sub_eq_zero.mp (norm_le_zero_iff.mp (hr.trans hz.le))
      simp [ha, hz]
    · let i : Fin N := ⟨0, hN⟩
      obtain ⟨ω⟩ := (inferInstance : Nonempty (Fin N → ι))
      have hm := h.moment i ω
      rw [resampleMean_real, hz, zero_pow (by decide : 2 ≠ 0)] at hm
      have hnz := (expect_eq_zero_iff_of_nonneg (f := fun j =>
        ‖g i (Function.update ω i j)‖ ^ 2) (s := univ) (fun _ _ => sq_nonneg _)).mp
        (hm.antisymm (expect_nonneg fun _ _ => sq_nonneg _))
      have hg (j : ι) : g i (Function.update ω i j) = 0 :=
        norm_eq_zero.mp (sq_eq_zero_iff.mp (hnz j (mem_univ _)))
      have hs := h.support i ω p hp.1
      change f (x 0 ω) + ⟪resampleMean i (g i) ω, p - x 0 ω⟫ ≤ f p at hs
      simpa [resampleMean, hg, uniformMean_const, h.initial, hz, sub_nonpos] using hs
  · push Not at hz
    have hR := lt_of_le_of_ne ((norm_nonneg _).trans hr) (Ne.symm hz.1)
    have hG' := lt_of_le_of_ne hG (Ne.symm hz.2)
    refine (h.average_le hf hN (by positivity) hp.1 hr).trans_eq ?_
    have hsqrt := Real.sq_sqrt hn.le
    have hpos := Real.sqrt_pos.mpr hn
    field_simp
    rw [hsqrt]
    ring

/-- Independent uniform sampling of component gradients gives a projected stochastic
run for any finite horizon and any fixed step. Closedness and completeness are needed
here to construct projections, not to bound a given run. -/
theorem exists_uniformGradient [CompleteSpace H] [Nonempty ι] (N : ℕ) (t : ℝ)
    {F : ι → H → ℝ} (hc : ∀ j, ConvexOn ℝ S (F j)) (hcl : IsClosed S) (ha : a ∈ S)
    (hd : ∀ y ∈ S, ∀ j, DifferentiableAt ℝ (F j) y)
    (hG : ∀ y ∈ S, (𝔼 j, ‖gradient (F j) y‖ ^ 2) ≤ G ^ 2) :
    ∃ x : ℕ → (Fin N → ι) → H, IsStochasticSubgradient (uniformObjective F) S a t G x
      (fun i ω => gradient (F (ω i)) (x i.val ω)) := by
  have hf := convexOn_uniformObjective hc
  choose P hP using fun y => (existsUnique_nearestPoint ⟨a, ha⟩ hcl hf.1 y).exists
  let step (j : ι) (y : H) := P (y - t • gradient (F j) y)
  let x (k : ℕ) (ω : Fin N → ι) : H :=
    Nat.rec a (fun n y => if h : n < N then step (ω ⟨n, h⟩) y else y) k
  have hs (i : Fin N) (ω : Fin N → ι) :
      x (i.val + 1) ω = step (ω i) (x i.val ω) := by simp [x, i.isLt]
  have hm {k : ℕ} (hk : k ≤ N) (ω : Fin N → ι) : x k ω ∈ S := by
    cases k with
    | zero => exact ha
    | succ k =>
      rw [hs ⟨k, hk⟩]
      exact (hP _).1
  have hx (k : ℕ) (hk : k ≤ N) : PrefixAdapted k (x k) := by
    induction k with
    | zero => exact fun _ _ _ => rfl
    | succ k ih =>
      rw [funext (hs ⟨k, hk⟩)]
      exact PrefixAdapted.sample (i := ⟨k, hk⟩) (ih (Nat.le_of_succ_le hk)) step
  refine ⟨x, ha, fun _ => rfl, hx, fun i => ?_, fun i ω y hy => ?_, fun i ω => ?_,
    fun i ω => ?_⟩
  · exact PrefixAdapted.sample (i := i) (hx _ i.isLt.le) (fun j => gradient (F j))
  · have hd' := hd _ (hm i.isLt.le ω)
    rw [PrefixAdapted.resampleMean_gradient (i := i) (hx _ i.isLt.le) ω hd']
    exact add_inner_gradient_le_of_convexOn hf (hm i.isLt.le ω) hy
      (hasGradientAt_uniformObjective hd').differentiableAt
  · exact PrefixAdapted.resampleMean_gradient_sq_le (i := i) (hx _ i.isLt.le) ω
      (hG _ (hm i.isLt.le ω))
  · rw [hs]
    exact hP _

/-- A deterministic unconstrained subgradient run is the one-outcome model with zero
noise. In particular, the projection condition reduces to the ordinary update. -/
theorem IsStochasticSubgradient.of_deterministic {z d : ℕ → H}
    (hd : ∀ k < N, d k ∈ convexSubdiff (fun y => (f y : EReal)) (z k))
    (hG : ∀ k < N, ‖d k‖ ≤ G) (hs : ∀ k < N, z (k + 1) = z k - t • d k) :
    IsStochasticSubgradient f Set.univ (z 0) t G (fun k (_ : Fin N → Unit) => z k)
      (fun i _ => d i.val) := by
  refine ⟨Set.mem_univ _, fun _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun i _ y _ => ?_, fun i _ => ?_, fun i _ => ?_⟩
  · rw [resampleMean, uniformMean_const]
    exact mem_convexSubdiff_coe_iff.mp (hd _ i.isLt) y
  · rw [resampleMean, uniformMean_const]
    exact pow_le_pow_left₀ (norm_nonneg _) (hG _ i.isLt) 2
  · rw [hs _ i.isLt, mem_minimizers_halfSquaredDist_iff convex_univ]
    simp

/-- The expected bound specializes to the deterministic average bound, with no change
in constants and no optimality assumption on the comparator. -/
theorem stochasticSubgradient_deterministic_le {z d : ℕ → H}
    (hf : ConvexOn ℝ Set.univ f) (hN : 0 < N) (ht : 0 < t) (hr : ‖z 0 - p‖ ≤ R)
    (hd : ∀ k < N, d k ∈ convexSubdiff (fun y => (f y : EReal)) (z k))
    (hG : ∀ k < N, ‖d k‖ ≤ G) (hs : ∀ k < N, z (k + 1) = z k - t • d k) :
    f (iterateAverage z N) - f p ≤ (R ^ 2 + N * (t ^ 2 * G ^ 2)) / (2 * t * N) := by
  simpa only [Fintype.expect_const] using
    (IsStochasticSubgradient.of_deterministic hd hG hs).average_le hf hN ht (Set.mem_univ _) hr

end Optimlib
