/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Mirror-Prox on an interval and a disk

The interval separates predictions from corrections. A planar rotation attains
the uniform gap bound at the largest allowed step.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.MirrorProx

local notation "S" => Icc (-1 : ℝ) 1

theorem one_mem : (1 : ℝ) ∈ S := by norm_num

theorem domain_nonempty : Set.Nonempty S := ⟨1, one_mem⟩

noncomputable def P (x v : ℝ) : ℝ :=
  metricProjection domain_nonempty isClosed_Icc (convex_Icc ..) (x - v)

theorem prox : IsBregmanProx S S id P :=
  isBregmanProx_metricProjection domain_nonempty isClosed_Icc (convex_Icc ..)

/-- A translated point outside the interval gives a unique boundary minimizer. -/
theorem clipped_minimizer :
    P (1 / 2) 2 = -1 ∧
    minimizers (fun u : ℝ => ⟪(2 : ℝ), u⟫ + bregman (fun z => ‖z‖ ^ 2 / 2) id u (1 / 2)) S =
      {-1} := by
  have hs : IsBregmanStep S S id (1 / 2) 2 (-1) := by
    refine ⟨by norm_num, fun u hu => ?_⟩
    rw [Real.inner_apply, id_eq, id_eq]
    linarith [hu.1]
  exact ⟨(isBregmanStep_iff_metricProjection domain_nonempty isClosed_Icc (convex_Icc ..) _ _ _).mp hs,
    hs.minimizers_eq (isBregmanOn_quadratic S)⟩

/-- Testing only the center set misses a feasible descent direction. -/
theorem centers_only_not_enough :
    IsBregmanStep {0} {0} (id : ℝ → ℝ) 0 1 0 ∧ ¬ IsBregmanStep S {0} id 0 1 0 := by
  refine ⟨by simp [IsBregmanStep], fun hs => ?_⟩
  have h := hs.2 (-1) (by norm_num)
  norm_num [Real.inner_apply] at h

/-- With zero curvature, a valid certificate need not select a unique minimizer. -/
theorem flat_potential :
    IsBregmanStep S S (fun _ => 0) 0 0 0 ∧
    minimizers (fun u : ℝ => ⟪(0 : ℝ), u⟫ + bregman (fun _ => 0) (fun _ => 0) u 0) S ≠ {0} := by
  refine ⟨by norm_num [IsBregmanStep], fun he => ?_⟩
  have h : (1 : ℝ) ∈ ({0} : Set ℝ) := by
    rw [← he]
    exact ⟨one_mem, isMinOn_iff.mpr fun u _ => by simp [bregman]⟩
  norm_num at h

/-- A single prediction is `1/2`, but the correction from the same center is `3/4`. -/
theorem one_step :
    mirrorProxAverage P id (1 / 2) 1 1 = 1 / 2 ∧ mirrorProx P id (1 / 2) 1 = 3 / 4 := by
  have hy : viStep domain_nonempty isClosed_Icc (convex_Icc ..) id (1 / 2) 1 = 1 / 2 := by
    rw [viStep, metricProjection_of_mem] <;> norm_num
  constructor
  · simpa [mirrorProxAverage, iterateAverage] using
      (mirrorPredict_eq_viStep domain_nonempty isClosed_Icc (convex_Icc ..) prox id _ one_mem).trans hy
  · rw [mirrorProx_eq_extragradient domain_nonempty isClosed_Icc (convex_Icc ..) prox id _ one_mem,
      extragradient, hy, metricProjection_of_mem] <;> norm_num

/-- The nonconstant run starting at `1` has vanishing average gap. -/
theorem gap_limit :
    Tendsto (fun N => weakVIGap S id (mirrorProxAverage P id (1 / 2) 1 N)) atTop (𝓝 0) := by
  have hm : IsStronglyMonotoneOn S id 0 := by
    intro x _ y _
    rw [id_eq, id_eq, zero_mul, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  refine mirrorProx_gap_tendsto (convex_Icc ..) (isBregmanOn_quadratic S) prox hm
    LipschitzWith.id.lipschitzOnWith (by norm_num) (by norm_num) one_mem (Ω := 2) ?_
  intro u hu
  rw [bregman_quadratic, Real.norm_eq_abs, sq_abs]
  nlinarith [hu.1, hu.2]

/-- The weak gap on the interval is attained at the test point `z/2`. -/
theorem interval_gap {z : ℝ} (hz : z ∈ S) : weakVIGap S id z = z ^ 2 / 4 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨z / 2, ?_, ?_⟩, ?_⟩
  · constructor <;> linarith [hz.1, hz.2]
  · simp only [id_eq, Real.inner_apply]; ring
  · rintro _ ⟨u, _, rfl⟩
    simp only [id_eq, Real.inner_apply]
    nlinarith [sq_nonneg (u - z / 2)]

/-- At `tL = σ` the last center has positive gap forever, unlike the predictions. -/
theorem last_gap (N : ℕ) :
    weakVIGap S id ((mirrorProx P id 1)^[N + 1] 1) = 1 / 4 ∧
    weakVIGap S id (mirrorProxAverage P id 1 1 (N + 1)) = 0 := by
  have hy : mirrorPredict P id 1 1 = 0 := by
    rw [mirrorPredict, P, metricProjection_of_mem] <;> norm_num
  have hz : Function.IsFixedPt (mirrorProx P id 1) 1 := by
    rw [Function.IsFixedPt, mirrorProx, hy, P, metricProjection_of_mem] <;> norm_num
  have hfix (n : ℕ) : (mirrorProx P id 1)^[n] 1 = 1 := hz.iterate n
  have ha : mirrorProxAverage P id 1 1 (N + 1) = 0 := by
    simp [mirrorProxAverage, iterateAverage, hfix, hy]
  rw [hfix, ha, interval_gap one_mem, interval_gap (by norm_num : (0 : ℝ) ∈ S)]
  norm_num

/-- Doubling the critical step breaks the one-step estimate at the test point `0`. -/
theorem oversized_step :
    let d := bregman (fun z : ℝ => ‖z‖ ^ 2 / 2) id
    let y := mirrorPredict P id 2 1
    ¬ 2 * ⟪id y, y - 0⟫ ≤ d 0 1 - d 0 (mirrorProx P id 2 1) := by
  have hy : mirrorPredict P id 2 1 = -1 := by
    rw [mirrorPredict, P, metricProjection_of_mem] <;> norm_num
  have hz : mirrorProx P id 2 1 = 1 := by
    rw [mirrorProx, hy, P, metricProjection_eq_iff]
    refine ⟨one_mem, fun u hu => ?_⟩
    norm_num [Real.inner_apply]
    linarith [hu.2]
  norm_num [hy, hz, bregman_quadratic]

/-- Pointwise estimates can hold without a finite supremum of the test values. -/
theorem unbounded_line {N : ℕ} (hN : 0 < N) :
    let z := mirrorProxAverage (fun x v : ℝ => x - v) (fun _ => 1) 1 0 N
    (∀ u : ℝ, z - u ≤ (u ^ 2 / 2) / N) ∧ ¬ BddAbove ((fun u : ℝ => ⟪(1 : ℝ), z - u⟫) '' univ) := by
  intro z
  have hp : IsBregmanProx univ univ id (fun x v : ℝ => x - v) := by
    intro x _ v
    exact ⟨mem_univ _, fun u _ => by simp [show v + (x - v) = x by abel]⟩
  constructor
  · intro u
    have hm : IsStronglyMonotoneOn univ (fun _ : ℝ => (1 : ℝ)) 0 := by
      intro x _ y _; simp
    simpa [z, Real.inner_apply, bregman, Real.norm_eq_abs, sq_abs] using
      mirrorProx_inner_le (isBregmanOn_quadratic univ) hp hm
        (LipschitzWith.const 1).lipschitzOnWith zero_lt_one (by norm_num) (mem_univ 0) hN (mem_univ u)
  · rintro ⟨b, hb⟩
    have h := hb (mem_image_of_mem _ (mem_univ (z - (b + 1))))
    simp only [Real.inner_apply] at h
    linarith

local notation "E" => WithLp 2 (ℝ × ℝ)

noncomputable def rot (x : E) : E := WithLp.toLp 2 (-x.snd, x.fst)

/-- For a quarter turn on the radius-two disk, `N = t = L = σ = 1` and `Ω = 2`.
The lower bound uses the feasible test point `(1,-1)`. -/
theorem sharp_gap :
    let x : E := WithLp.toLp 2 (1, 1)
    let C := Metric.closedBall x 2
    let Q := fun a v : E => metricProjection (Metric.nonempty_closedBall.mpr (by norm_num))
      Metric.isClosed_closedBall (convex_closedBall x 2) (a - v)
    weakVIGap C rot (mirrorProxAverage Q rot 1 x 1) = 2 := by
  intro x C Q
  have hx : x ∈ C := Metric.mem_closedBall_self (by norm_num)
  have hc : Convex ℝ C := convex_closedBall x 2
  have hp : IsBregmanProx C C id Q :=
    isBregmanProx_metricProjection ⟨x, hx⟩ Metric.isClosed_closedBall hc
  have hm : IsStronglyMonotoneOn C rot 0 := by
    intro a _ b _
    simp [rot, WithLp.prod_inner_apply]
    linarith
  have hl : LipschitzOnWith 1 rot C := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a _ b _
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [rot, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    linarith
  have hΩ (u : E) (hu : u ∈ C) : bregman (fun z => ‖z‖ ^ 2 / 2) id u x ≤ 2 := by
    have hr : ‖u - x‖ ≤ 2 := by rwa [← dist_eq_norm, ← Metric.mem_closedBall]
    rw [bregman_quadratic]
    linarith [pow_le_pow_left₀ (norm_nonneg _) hr 2]
  apply le_antisymm
  · simpa using (mirrorProx_gap_le hc (isBregmanOn_quadratic C) hp hm hl zero_lt_one
      (by norm_num) hx hΩ (by decide : 0 < 1)).2.2
  let p : E := WithLp.toLp 2 (1, -1)
  have hmem (u : E) : u ∈ C ↔ ‖u - x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [sq_le_sq₀ (norm_nonneg _) (by norm_num), ← dist_eq_norm, ← Metric.mem_closedBall]
  have hpc : p ∈ C := by
    rw [hmem]; norm_num [p, x, WithLp.prod_norm_sq_eq_of_L2]
  have hy : mirrorProxAverage Q rot 1 x 1 = x - rot x := by
    simp only [mirrorProxAverage, iterateAverage, Finset.sum_range_one, Nat.cast_one,
      inv_one, one_smul, Function.iterate_zero_apply, mirrorPredict, Q]
    apply metricProjection_of_mem
    rw [hmem]; norm_num [x, rot, WithLp.prod_norm_sq_eq_of_L2]
  rw [hy, weakVIGap]
  refine le_csSup_of_le ?_ (mem_image_of_mem _ hpc) ?_
  · exact ((isCompact_closedBall x 2).image_of_continuousOn
      (hl.continuousOn.inner (continuousOn_const.sub continuousOn_id))).bddAbove
  · norm_num [p, x, rot, WithLp.prod_inner_apply, Real.inner_apply]

end Optimlib.Examples.MirrorProx

#print axioms Optimlib.bregman
#print axioms Optimlib.IsBregmanOn
#print axioms Optimlib.IsBregmanStep
#print axioms Optimlib.IsBregmanProx
#print axioms Optimlib.exists_bregmanProx
#print axioms Optimlib.IsBregmanOn.nonneg
#print axioms Optimlib.bregman_three_point
#print axioms Optimlib.IsBregmanStep.three_point
#print axioms Optimlib.IsBregmanStep.minimizers_eq
#print axioms Optimlib.bregman_quadratic
#print axioms Optimlib.isBregmanOn_quadratic
#print axioms Optimlib.isBregmanStep_iff_metricProjection
#print axioms Optimlib.isBregmanProx_metricProjection
#print axioms Optimlib.mirrorPredict
#print axioms Optimlib.mirrorProx
#print axioms Optimlib.mirrorProxAverage
#print axioms Optimlib.weakVIGap
#print axioms Optimlib.mirrorPredict_eq_viStep
#print axioms Optimlib.mirrorProx_eq_extragradient
#print axioms Optimlib.mirrorProx_mem
#print axioms Optimlib.mirrorProx_step_le
#print axioms Optimlib.mirrorProxAverage_mem
#print axioms Optimlib.mirrorProx_inner_le
#print axioms Optimlib.mirrorProx_gap_le
#print axioms Optimlib.mirrorProx_gap_tendsto
#print axioms Optimlib.Examples.MirrorProx.one_mem
#print axioms Optimlib.Examples.MirrorProx.domain_nonempty
#print axioms Optimlib.Examples.MirrorProx.P
#print axioms Optimlib.Examples.MirrorProx.prox
#print axioms Optimlib.Examples.MirrorProx.clipped_minimizer
#print axioms Optimlib.Examples.MirrorProx.centers_only_not_enough
#print axioms Optimlib.Examples.MirrorProx.flat_potential
#print axioms Optimlib.Examples.MirrorProx.one_step
#print axioms Optimlib.Examples.MirrorProx.gap_limit
#print axioms Optimlib.Examples.MirrorProx.interval_gap
#print axioms Optimlib.Examples.MirrorProx.last_gap
#print axioms Optimlib.Examples.MirrorProx.oversized_step
#print axioms Optimlib.Examples.MirrorProx.unbounded_line
#print axioms Optimlib.Examples.MirrorProx.rot
#print axioms Optimlib.Examples.MirrorProx.sharp_gap
