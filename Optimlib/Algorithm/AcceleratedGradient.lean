/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.ProximalGradient
import Mathlib.Tactic.Module

/-!
# Accelerated proximal gradient descent

Starting at `x₀`, take a forward–backward step from `y₀ = x₀`. At index `k ≥ 1`,
extrapolate with momentum `(k - 1) / (k + 2)` before the next step. The potential
combines the objective gap with a squared distance. Its decrease does not require
the objective values to decrease. Only the positive iterates need to be feasible.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The point at which to evaluate the gradient. At index zero the difference vanishes. -/
noncomputable def acceleratedExtrapolate (x : ℕ → H) (k : ℕ) : H :=
  x k + (((k : ℝ) - 1) / (k + 2)) • (x k - x (k - 1))

@[simp] theorem acceleratedExtrapolate_zero (x : ℕ → H) :
    acceleratedExtrapolate x 0 = x 0 := by simp [acceleratedExtrapolate]

/-- At positive indices the weight on the objective gap is `2t ((k + 1) / 2)²`.
At zero the potential needs no objective value. -/
noncomputable def acceleratedPotential (F : H → ℝ) (t : ℝ) (x : ℕ → H) (p : H) : ℕ → ℝ
  | 0 => ‖x 0 - p‖ ^ 2
  | i + 1 => 2 * t * (((i : ℝ) + 2) / 2) ^ 2 * (F (x (i + 1)) - F p) +
      ‖x (i + 1) - p + ((i : ℝ) / 2) • (x (i + 1) - x i)‖ ^ 2

variable [FiniteDimensional ℝ H]

/-- Accelerated proximal gradient descent with a fixed step `t`. -/
noncomputable def acceleratedProximalGradient (f : H → ℝ) (g : H → EReal) (t : ℝ) (x₀ : H) :
    ℕ → H :=
  let step := fun y => prox g t (y - t • gradient f y)
  Nat.twoStepInduction x₀ (step x₀) fun i a b => step (b + ((i : ℝ) / (i + 3)) • (b - a))

@[simp] theorem acceleratedProximalGradient_zero (f : H → ℝ) (g : H → EReal) (t : ℝ) (x₀ : H) :
    acceleratedProximalGradient f g t x₀ 0 = x₀ := rfl

theorem acceleratedProximalGradient_succ (f : H → ℝ) (g : H → EReal) (t : ℝ) (x₀ : H) (i : ℕ) :
    let x := acceleratedProximalGradient f g t x₀
    let y := acceleratedExtrapolate x i
    x (i + 1) = prox g t (y - t • gradient f y) := by
  intro x
  dsimp only
  cases i with
  | zero => rw [acceleratedExtrapolate_zero]; rfl
  | succ i =>
    rw [acceleratedExtrapolate, Nat.cast_succ, add_sub_cancel_right, Nat.succ_sub_one,
      show (i : ℝ) + 1 + 2 = i + 3 by ring]
    rfl

/-- The starting point and the recurrence specify one orbit. Interpreting its `prox` and
`gradient` as a minimizer and a derivative requires the hypotheses in the estimates below. -/
theorem existsUnique_acceleratedProximalGradient (f : H → ℝ) (g : H → EReal) (t : ℝ) (x₀ : H) :
    ∃! x : ℕ → H, x 0 = x₀ ∧ ∀ i, let y := acceleratedExtrapolate x i
      x (i + 1) = prox g t (y - t • gradient f y) := by
  refine ⟨acceleratedProximalGradient f g t x₀,
    ⟨rfl, acceleratedProximalGradient_succ f g t x₀⟩, ?_⟩
  rintro x ⟨hx, hs⟩
  funext k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => exact hx
    | succ i =>
      rw [hs, acceleratedProximalGradient_succ]
      simp only [acceleratedExtrapolate, ih i (by omega), ih (i - 1) (by omega)]

variable {f : H → ℝ} {g : H → EReal} {t : ℝ} {x : ℕ → H} {p : H} {L : ℝ≥0} {k : ℕ}

section Composite

variable (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
  (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
  (hstep : ∀ i, let y := acceleratedExtrapolate x i
    x (i + 1) = prox g t (y - t • gradient f y))

include hg hgc hgl ht hstep

/-- Extrapolation need not preserve the domain, but every backward step returns to it. -/
theorem acceleratedProximalGradient_mem (hk : 0 < k) : x k ∈ effectiveDomain g := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  -- This is the first ordinary forward–backward step from the extrapolated point.
  let step := fun y => prox g t (y - t • gradient f y)
  rw [hstep]
  exact proximalGradient_mem (f := f) hg hgc hgl ht
    (x := fun j => step^[j] (acceleratedExtrapolate x i))
    (fun j => Function.iterate_succ_apply' _ _ _) (Nat.succ_pos 0)

include hc hd hlip hLt hp

/-- The accelerated potential is nonincreasing, including the step from index zero.
For a positive index `k`, compare the forward–backward step with the point on the
segment from `x k` to `p` at fraction `2 / (k + 2)`. -/
theorem acceleratedProximalGradient_potential_le (k : ℕ) :
    acceleratedPotential (compositeValue f g) t x p (k + 1) ≤
      acceleratedPotential (compositeValue f g) t x p k := by
  cases k with
  | zero =>
    have h := proximalGradient_step_le hc hd hlip hg hgc hgl ht hLt hp.1 (hstep 0)
    rw [acceleratedExtrapolate_zero, le_div_iff₀' (by positivity)] at h
    simpa [acceleratedPotential] using le_sub_iff_add_le.mp h
  | succ i =>
    let s := (((i + 1 : ℕ) : ℝ) + 2) / 2
    let θ := 2 / (((i + 1 : ℕ) : ℝ) + 2)
    let q := (1 - θ) • x (i + 1) + θ • p
    have hs : 0 < s := by unfold s; positivity
    have hθ : s * θ = 1 := by unfold s θ; field_simp
    have ha : 0 ≤ 1 - θ := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity)))
    have hb : 0 ≤ θ := by unfold θ; positivity
    have hab : 1 - θ + θ = 1 := sub_add_cancel _ _
    have hx := acceleratedProximalGradient_mem hg hgc hgl ht hstep (Nat.succ_pos i)
    have hconv := convexOn_compositeValue hc hg hgc
    have hq : q ∈ effectiveDomain g := hconv.1 hx hp.1 ha hb hab
    have h := proximalGradient_step_le hc hd hlip hg hgc hgl ht hLt hq (hstep (i + 1))
    have hcq := mul_le_mul_of_nonneg_left (hconv.2 hx hp.1 ha hb hab) hs.le
    rw [smul_eq_mul, smul_eq_mul, mul_add s, ← mul_assoc, mul_sub s, mul_one, hθ,
      ← mul_assoc, hθ, one_mul] at hcq
    -- Scaling both displacements from `q` by `s = 1 / θ` gives the two potential terms.
    have hsq : s • q = (s - 1) • x (i + 1) + p := by
      unfold q
      rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, hθ, one_smul]
    have hy : s • (acceleratedExtrapolate x (i + 1) - q) =
        x (i + 1) - p + ((i : ℝ) / 2) • (x (i + 1) - x i) := by
      have hβ : s * ((((i + 1 : ℕ) : ℝ) - 1) / (((i + 1 : ℕ) : ℝ) + 2)) = i / 2 := by
        unfold s
        field_simp
        push_cast
        ring
      rw [smul_sub, hsq, acceleratedExtrapolate, smul_add, smul_smul, hβ, Nat.add_sub_cancel]
      module
    have hz : s • (x (i + 1 + 1) - q) =
        x (i + 1 + 1) - p + (((i + 1 : ℕ) : ℝ) / 2) • (x (i + 1 + 1) - x (i + 1)) := by
      rw [smul_sub, hsq]
      unfold s
      module
    have hscaled := mul_le_mul_of_nonneg_left ((le_div_iff₀' (by positivity)).mp h) (sq_nonneg s)
    have hnorm (v : H) : s ^ 2 * ‖v‖ ^ 2 = ‖s • v‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
    rw [mul_sub (s ^ 2), hnorm, hnorm, hy, hz] at hscaled
    -- Convexity charges the old gap with `s (s - 1) = ((k + 1) / 2)² - 1/4`.
    have hgap := sub_nonneg.mpr (isMinOn_iff.mp hp.2 _ hx)
    have hw := mul_le_mul_of_nonneg_left hcq (show 0 ≤ 2 * t * s by positivity)
    simp only [acceleratedPotential, s, q, Nat.cast_add, Nat.cast_one] at hscaled hw ⊢
    linarith only [hscaled, hw, mul_nonneg ht.le hgap]

/-- The last objective gap is at most `2 ‖x₀ - p‖² / (t (k + 1)²)` for `k ≥ 1`. -/
theorem acceleratedProximalGradient_gap_le (hk : 0 < k) :
    compositeValue f g (x k) - compositeValue f g p ≤
      2 * ‖x 0 - p‖ ^ 2 / (t * ((k : ℝ) + 1) ^ 2) := by
  have hanti := antitone_nat_of_succ_le
    (acceleratedProximalGradient_potential_le hc hd hlip hg hgc hgl ht hLt hp hstep)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h := hanti (Nat.zero_le (i + 1))
  rw [acceleratedPotential, acceleratedPotential] at h
  rw [le_div_iff₀ (by positivity), Nat.cast_succ]
  linarith only [(le_add_of_nonneg_right (sq_nonneg _)).trans h]

/-- A sufficient step count for a positive objective tolerance. -/
theorem acceleratedProximalGradient_gap_le_epsilon (hk : 0 < k) {ε : ℝ} (hε : 0 < ε)
    (hcount : √(2 * ‖x 0 - p‖ ^ 2 / (t * ε)) ≤ (k : ℝ) + 1) :
    compositeValue f g (x k) - compositeValue f g p ≤ ε := by
  refine (acceleratedProximalGradient_gap_le hc hd hlip hg hgc hgl ht hLt hp hstep hk).trans ?_
  rw [div_le_iff₀ (by positivity)]
  linarith only [(div_le_iff₀ (by positivity)).mp (Real.sqrt_le_iff.mp hcount).2]

/-- The objective gaps tend to zero. This does not assert convergence of the points. -/
theorem acceleratedProximalGradient_tendsto_gap :
    Tendsto (fun i => compositeValue f g (x i) - compositeValue f g p) atTop (𝓝 0) := by
  have h : Tendsto (fun i : ℕ => (i : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  exact squeeze_zero' ((eventually_gt_atTop 0).mono fun _ hi =>
    sub_nonneg.mpr (isMinOn_iff.mp hp.2 _ (acceleratedProximalGradient_mem hg hgc hgl ht hstep hi)))
    ((eventually_gt_atTop 0).mono fun _ hi =>
      acceleratedProximalGradient_gap_le hc hd hlip hg hgc hgl ht hLt hp hstep hi)
    (tendsto_const_nhds.div_atTop
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp h).const_mul_atTop ht))

end Composite

/-! ## The smooth case -/

/-- With no nonsmooth term, each update is a gradient step from the extrapolated point. -/
theorem acceleratedProximalGradient_succ_of_zero (f : H → ℝ) (ht : 0 < t) (x₀ : H) (i : ℕ) :
    let x := acceleratedProximalGradient f (fun _ => 0) t x₀
    let y := acceleratedExtrapolate x i
    x (i + 1) = y - t • gradient f y := by
  simpa only [prox_zero ht] using acceleratedProximalGradient_succ f (fun _ => 0) t x₀ i

/-- The same last-iterate rate holds for accelerated smooth gradient descent. -/
theorem acceleratedGradient_gap_le (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : p ∈ minimizers f Set.univ)
    (hstep : ∀ i, let y := acceleratedExtrapolate x i
      x (i + 1) = y - t • gradient f y) (hk : 0 < k) :
    f (x k) - f p ≤ 2 * ‖x 0 - p‖ ^ 2 / (t * ((k : ℝ) + 1) ^ 2) := by
  have hmin : p ∈ minimizers (compositeValue f (fun _ => 0))
      (effectiveDomain (fun _ => 0)) := by
    simpa [mem_minimizers_iff, isMinOn_iff, compositeValue, effectiveDomain] using hp
  simpa only [compositeValue, EReal.toReal_zero, add_zero] using
    acceleratedProximalGradient_gap_le hc hd hlip (isProperFunction_zero H)
      (convex_realEpigraph_zero H) lowerSemicontinuous_const ht hLt hmin
      (x := x) (by simpa only [prox_zero ht] using hstep) hk

end Optimlib
