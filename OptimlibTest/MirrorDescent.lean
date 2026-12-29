import Optimlib

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib.Examples.MirrorDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {x w : ℕ → H} {f : H → ℝ} {t G : ℝ} {N : ℕ}

theorem euclidean_average (hf : ConvexOn ℝ univ f) (ht : 0 < t) (hN : 0 < N) (p : H)
    (hw : ∀ i < N, w i ∈ convexSubdiff (fun y => (f y : EReal)) (x i))
    (hG : ∀ i < N, ‖w i‖ ≤ G) (hs : ∀ i < N, x (i + 1) = x i - t • w i) :
    f (iterateAverage x N) - f p ≤ ‖p - x 0‖ ^ 2 / (2 * t * N) + t * G ^ 2 / 2 := by
  have hP : IsBregmanProx univ univ (id : H → H) (fun a v => a - v) := by
    intro a _ v
    refine ⟨mem_univ _, fun y _ => ?_⟩
    simp [add_comm v]
  refine (mirrorDescent_average_le (isBregmanOn_quadratic univ) hP hf ht hN (mem_univ _)
    (mem_univ p) (fun i hi y _ => mem_convexSubdiff_coe_iff.mp (hw i hi) y) hG hs).2.trans_eq ?_
  rw [bregman_quadratic, div_div, mul_assoc, mul_one]

theorem zero_slope (a : H) (ht : 0 < t) (hN : 0 < N) (hf : ConvexOn ℝ univ f)
    (ha : (0 : H) ∈ convexSubdiff (fun y => (f y : EReal)) a) :
    f (iterateAverage (fun _ => a) N) - f a ≤ 0 := by
  simpa using euclidean_average (x := fun _ => a) (w := fun _ => 0) (G := 0)
    hf ht hN a (fun _ _ => ha) (by simp) (by simp)

theorem entropy_linear_average {ι : Type*} [Fintype ι] [Nonempty ι] (v : EuclideanSpace ℝ ι)
    {p : EuclideanSpace ℝ ι} (hp : p ∈ probabilitySimplex ι) (ht : 0 < t) (hN : 0 < N) :
    let z := fun i : ℕ => (fun a => entropyProx a (t • v))^[i] (softmax 0)
    iterateAverage z N ∈ probabilitySimplex ι ∧
      ⟪v, iterateAverage z N⟫ - ⟪v, p⟫ ≤ Real.log (Fintype.card ι) / (t * N) + t * ‖v‖ ^ 2 / 2 := by
  intro z
  have hc : ConvexOn ℝ (probabilitySimplex ι) (fun y => ⟪v, y⟫) :=
    (innerSL ℝ v).toLinearMap.convexOn (convex_probabilitySimplex ι)
  have h := mirrorDescent_average_le (x := z) (w := fun _ => v) (G := ‖v‖)
    (isBregmanOn_negEntropy ι) (isBregmanProx_entropyProx ι) hc ht hN
    (softmax_mem_positiveSimplex 0) hp (fun i _ y _ => by rw [inner_sub_right]; linarith)
    (fun _ _ => le_rfl) (fun i _ => Function.iterate_succ_apply' _ i _)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [show z 0 = softmax 0 from rfl, bregman_negEntropy hp (softmax_mem_positiveSimplex _), mul_one]
  exact add_le_add (div_le_div_of_nonneg_right (relativeEntropy_softmax_zero_le hp)
    (by positivity)) le_rfl

theorem exp_missing_step :
    IsBregmanStep univ univ (gradient Real.exp) 0 0 0 ∧
      ¬ ∃ b, IsBregmanStep univ univ (gradient Real.exp) 0 1 b := by
  refine ⟨by simp [IsBregmanStep], ?_⟩
  rintro ⟨b, hb⟩
  have h := hb.2 (b - 1) (mem_univ _)
  rw [(Real.hasDerivAt_exp b).hasGradientAt'.gradient,
    (Real.hasDerivAt_exp 0).hasGradientAt'.gradient, Real.exp_zero, Real.inner_apply] at h
  linarith only [h, Real.exp_pos b]

variable [CompleteSpace H]

private theorem quadratic_data :
    let h := fun a : H => ‖a‖ ^ 2 / 2
    gradient h = id ∧ Differentiable ℝ h ∧ ConvexOn ℝ univ h := by
  intro h
  have he : halfSquaredDist (0 : H) = h := by ext; simp [halfSquaredDist, h]
  have dh (a : H) : HasGradientAt h a a := by
    simpa only [he, sub_zero] using hasGradientAt_halfSquaredDist 0 a
  have hg : gradient h = id := funext fun a => (dh a).gradient
  have hd : Differentiable ℝ h := fun a => (dh a).differentiableAt
  refine ⟨hg, hd, ?_⟩
  rw [convexOn_iff_gradient_monotone isOpen_univ convex_univ hd.differentiableOn, hg]
  exact fun _ _ _ _ => real_inner_self_nonneg

theorem euclidean_last_iterate {L : ℝ≥0} (hf : ConvexOn ℝ univ f) (df : Differentiable ℝ f)
    (hL : 0 < L) (hl : LipschitzWith L (gradient f)) (p : H)
    (hs : ∀ i, x (i + 1) = x i - (L : ℝ)⁻¹ • gradient f (x i)) (hN : 0 < N) :
    f (x N) - f p ≤ (L : ℝ) * ‖p - x 0‖ ^ 2 / (2 * N) := by
  let h := fun a : H => ‖a‖ ^ 2 / 2
  obtain ⟨hg, dh, hc⟩ := quadratic_data (H := H)
  have hr : HasRelativeBoundsOn univ univ f h 0 L := by
    refine ⟨Subset.rfl, hc, fun a _ => dh a, fun a _ => df a, le_rfl, L.coe_nonneg, hL, ?_, ?_⟩
    · intro a ha b hb
      rw [zero_mul, bregman]
      linarith only [add_inner_gradient_le_of_convexOn hf ha hb (df a)]
    · intro a _ b _
      rw [hg, bregman_quadratic, bregman]
      linarith only [(lipschitzWith_gradient_iff_quadratic_upper hf df hL).mp hl a b]
  have hstep (i : ℕ) : IsBregmanStep univ univ (gradient h) (x i)
      ((L : ℝ)⁻¹ • gradient f (x i)) (x (i + 1)) := by
    rw [hg, hs]
    refine ⟨mem_univ _, fun y _ => ?_⟩
    simp [add_comm ((L : ℝ)⁻¹ • gradient f (x i))]
  refine (relativeGradient_gap_le hr (mem_univ _) (mem_univ p) hstep hN).trans_eq ?_
  rw [hg, bregman_quadratic, ← mul_div_assoc, div_div]

theorem boundary_comparator :
    let h := fun a : ℝ => ‖a‖ ^ 2 / 2
    HasRelativeBoundsOn (Ici 0) (Ioi 0) h h 1 2 ∧
      IsBregmanStep (Ici 0) (Ioi 0) (gradient h) 2 ((2 : ℝ)⁻¹ • gradient h 2) 1 ∧
      h 1 - h 0 ≤ bregman h (gradient h) 0 2 - 2 * bregman h (gradient h) 0 1 := by
  intro h
  obtain ⟨hg, dh, hc⟩ := quadratic_data (H := ℝ)
  have hr : HasRelativeBoundsOn (Ici 0) (Ioi 0) h h 1 2 := by
    refine ⟨Ioi_subset_Ici_self, hc.subset (subset_univ _) (convex_Ici _),
      fun a _ => dh a, fun a _ => dh a, zero_le_one, by norm_num, zero_lt_two, ?_, ?_⟩
    · simp
    · intro a _ b _
      rw [hg, bregman_quadratic]
      exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hs : IsBregmanStep (Ici 0) (Ioi 0) (gradient h) 2 ((2 : ℝ)⁻¹ • gradient h 2) 1 := by
    rw [hg]
    norm_num [IsBregmanStep, Real.inner_apply]
  refine ⟨hr, hs, ?_⟩
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, one_mul] using
    relativeGradient_step_le hr (mem_Ioi.mpr zero_lt_two) (mem_Ici.mpr le_rfl) hs

theorem full_curvature_one_step (a : H) :
    let h := fun y : H => ‖y‖ ^ 2 / 2
    let z := fun i : ℕ => if i = 0 then a else 0
    (∀ i, IsBregmanStep univ univ (gradient h) (z i) (gradient h (z i)) (z (i + 1))) ∧
      ∀ n : ℕ, bregman h (gradient h) 0 (z (n + 1)) ≤ 0 := by
  intro h z
  obtain ⟨hg, dh, hc⟩ := quadratic_data (H := H)
  have hr : HasRelativeBoundsOn univ univ h h 1 1 := by
    apply HasRelativeBoundsOn.of_convexOn isOpen_univ hc dh.differentiableOn dh.differentiableOn
      zero_le_one le_rfl zero_lt_one <;>
      simpa only [one_mul, sub_self] using convexOn_const (0 : ℝ) hc.1
  have hp : (0 : H) ∈ minimizers h univ := by
    refine ⟨mem_univ _, isMinOn_iff.mpr fun y _ => ?_⟩
    simp [h]
    positivity
  have hs (i : ℕ) : IsBregmanStep univ univ (gradient h) (z i) (gradient h (z i)) (z (i + 1)) := by
    rw [hg]
    simp [IsBregmanStep, z]
  refine ⟨hs, fun n => ?_⟩
  have hrate := relativeGradient_bregman_le_geometric (x := z) hr zero_lt_one (mem_univ _) hp
    (fun i => by simpa using hs i)
  simpa using hrate.2 (n + 1)

theorem flat_reference_no_norm_contraction :
    let h := fun _ : ℝ => (0 : ℝ)
    HasRelativeBoundsOn univ univ h h 1 1 ∧
      IsBregmanStep univ univ (gradient h) 0 (gradient h 0) 1 ∧
      bregman h (gradient h) 0 1 = 0 ∧ (0 : ℝ) < ‖(1 : ℝ) - 0‖ := by
  intro h
  have hg : gradient h = fun _ => 0 :=
    funext fun x => (hasDerivAt_const x (0 : ℝ)).hasGradientAt'.gradient
  refine ⟨?_, by simp [IsBregmanStep, hg], by simp [bregman, hg, h], by norm_num⟩
  exact HasRelativeBoundsOn.of_convexOn isOpen_univ (convexOn_const 0 convex_univ)
    (differentiableOn_const 0) (differentiableOn_const 0) zero_le_one le_rfl zero_lt_one
    (convexOn_const _ convex_univ) (convexOn_const _ convex_univ)

end Optimlib.Examples.MirrorDescent

#print axioms Optimlib.mirrorDescent_average_le
#print axioms Optimlib.relativeGradient_step_le
#print axioms Optimlib.relativeGradient_gap_le
#print axioms Optimlib.relativeGradient_bregman_le_geometric
#print axioms Optimlib.Examples.MirrorDescent.euclidean_average
#print axioms Optimlib.Examples.MirrorDescent.zero_slope
#print axioms Optimlib.Examples.MirrorDescent.entropy_linear_average
#print axioms Optimlib.Examples.MirrorDescent.exp_missing_step
#print axioms Optimlib.Examples.MirrorDescent.euclidean_last_iterate
#print axioms Optimlib.Examples.MirrorDescent.boundary_comparator
#print axioms Optimlib.Examples.MirrorDescent.full_curvature_one_step
#print axioms Optimlib.Examples.MirrorDescent.flat_reference_no_norm_contraction
