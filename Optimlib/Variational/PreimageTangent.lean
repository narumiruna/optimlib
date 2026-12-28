/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.QuadraticModel
public import Optimlib.Analysis.TangentSet
public import Mathlib.Topology.Order.LocalExtr
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Tangents to a preimage under an error bound

A local bound on the cost of restoring feasibility lifts first- and second-order
feasible perturbations from the image space. The second-order expansion also gives
a necessary condition for a constrained local minimum along a critical direction.
-/

public section

set_option autoImplicit false

open Filter Asymptotics
open scoped Topology

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : X → Y} {S : Set Y} {x d p : X}

/-- Strict differentiability allows the base of a difference quotient to move. -/
private theorem tendsto_scaled_increment (hF : HasStrictFDerivAt F (fderiv ℝ F x) x)
    {a v : ℕ → X} {s : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 x))
    (hs : Tendsto s atTop (𝓝 0)) (hne : ∀ᶠ i in atTop, s i ≠ 0)
    (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun i => (s i)⁻¹ • (F (a i + s i • v i) - F (a i))) atTop
      (𝓝 (fderiv ℝ F x p)) := by
  have ha' : Tendsto (fun i => a i + s i • v i) atTop (𝓝 x) := by
    simpa using ha.add (hs.smul hv)
  have hr := hF.isLittleO.comp_tendsto (ha'.prodMk_nhds ha)
  simp only [Function.comp_def, add_sub_cancel_left, map_smul] at hr
  have hO : (fun i => s i • v i) =O[atTop] s := by
    simpa using (isBigO_refl s atTop).smul (hv.isBigO_one ℝ)
  have h := (hr.trans_isBigO hO).tendsto_inv_smul_nhds_zero.add
    (((fderiv ℝ F x).continuous.tendsto p).comp hv)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hne] with i hi
  simp only [Function.comp_apply, smul_sub, inv_smul_smul₀ hi, sub_add_cancel]

private theorem tendsto_parabolic_scales (x d : X) {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0)) :
    Tendsto (fun i => x + t i • d) atTop (𝓝 x) ∧
      Tendsto (fun i => t i ^ 2 / 2) atTop (𝓝 0) ∧ ∀ᶠ i in atTop, t i ^ 2 / 2 ≠ 0 := by
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  refine ⟨?_, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := x)).add (ht₀.smul (tendsto_const_nhds (x := d)))
  · simpa using (ht₀.pow 2).div_const 2
  · filter_upwards [hpos] with i (hi : 0 < t i)
    positivity

/-- The second-order quotient along a parabola with convergent accelerations. -/
private theorem tendsto_parabolic_quotient (hF : ContDiffAt ℝ 2 F x) (d : X)
    {t : ℕ → ℝ} {v : ℕ → X} (ht : Tendsto t atTop (𝓝[>] 0))
    (hv : Tendsto v atTop (𝓝 p)) :
    Tendsto (fun i => (t i ^ 2 / 2)⁻¹ • (F (x + t i • d + (t i ^ 2 / 2) • v i) -
      (F x + t i • fderiv ℝ F x d))) atTop (𝓝 (fderiv ℝ F x p + directionalSecond F x d)) := by
  obtain ⟨ha, hs, hne⟩ := tendsto_parabolic_scales x d ht
  have hshift := tendsto_scaled_increment (hF.hasStrictFDerivAt_fderiv (by simp)) ha hs hne hv
  have ht₀ := (tendsto_nhdsWithin_iff.mp ht).1
  have hr := ((isLittleO_taylor_two_line hF d).comp_tendsto ht₀).const_mul_right
    (inv_ne_zero (two_ne_zero : (2 : ℝ) ≠ 0))
  simp only [Function.comp_def, inv_mul_eq_div] at hr
  have h := (hshift.add hr.tendsto_inv_smul_nhds_zero).add
    (tendsto_const_nhds (x := directionalSecond F x d))
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hne] with i hi
  rw [← smul_add, sub_add_sub_cancel, ← sub_sub, smul_sub, inv_smul_smul₀ hi, sub_add_cancel]

/-- At either scale `s`, the error bound corrects the trial points by `o(s)`. -/
private theorem exists_lifted_sequence (hx : F x ∈ S)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 x, ∀ b ∈ S, ∃ u : X, F u ∈ S ∧ ‖u - a‖ ≤ C * ‖F a - b‖)
    {a : ℕ → X} {b v : ℕ → Y} {s : ℕ → ℝ} {q : Y}
    (ha : Tendsto a atTop (𝓝 x)) (hs : Tendsto s atTop (𝓝 0))
    (hne : ∀ᶠ i in atTop, s i ≠ 0)
    (hl : Tendsto (fun i => (s i)⁻¹ • (F (a i + s i • p) - b i)) atTop (𝓝 q))
    (hv : Tendsto v atTop (𝓝 q)) (hS : ∀ᶠ i in atTop, b i + s i • v i ∈ S) :
    ∃ w : ℕ → X, Tendsto w atTop (𝓝 p) ∧ ∀ᶠ i in atTop, a i + s i • w i ∈ F ⁻¹' S := by
  obtain ⟨C, _, hb⟩ := hb
  let z := fun i => a i + s i • p
  let y := fun i => b i + s i • v i
  have hz : Tendsto z atTop (𝓝 x) := by
    simpa [z] using ha.add (hs.smul (tendsto_const_nhds (x := p)))
  have h : ∀ᶠ i in atTop, ∃ u : F ⁻¹' S, ‖(u : X) - z i‖ ≤ C * ‖F (z i) - y i‖ := by
    filter_upwards [hz.eventually hb, hS] with i hi hsi
    obtain ⟨u, hu, hd⟩ := hi (y i) hsi
    exact ⟨⟨u, hu⟩, hd⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  let : Nonempty (F ⁻¹' S) := ⟨⟨x, hx⟩⟩
  choose! u hu using hN
  have hr : Tendsto (fun i => (s i)⁻¹ • (F (z i) - y i)) atTop (𝓝 0) := by
    have hsub := hl.sub hv
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [hne] with i hi
    simp only [z, y, ← sub_sub, smul_sub, inv_smul_smul₀ hi]
  have hc : Tendsto (fun i => (s i)⁻¹ • ((u i : X) - z i)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using hr.norm.const_mul C)
    filter_upwards [eventually_ge_atTop N] with i hi
    rw [norm_smul, norm_smul, mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hu i hi) (norm_nonneg _)
  refine ⟨fun i => p + (s i)⁻¹ • ((u i : X) - z i),
    by simpa using (tendsto_const_nhds (x := p)).add hc, ?_⟩
  filter_upwards [hne] with i hi
  rw [smul_add, smul_inv_smul₀ hi, ← add_assoc, show a i + s i • p = z i from rfl,
    add_sub_cancel]
  exact (u i).property

/-- Under a local error bound, tangency of the linearized image lifts to the preimage. -/
theorem mem_posTangentConeAt_preimage_of_bound (hx : F x ∈ S) (hF : ContDiffAt ℝ 1 F x)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 x, ∀ b ∈ S, ∃ u : X, F u ∈ S ∧ ‖u - a‖ ≤ C * ‖F a - b‖)
    (hd : fderiv ℝ F x d ∈ posTangentConeAt S (F x)) :
    d ∈ posTangentConeAt (F ⁻¹' S) x := by
  obtain ⟨t, ht, v, hv, hS⟩ := (mem_posTangentConeAt_iff_exists_tendsto hx).mp hd
  obtain ⟨ht₀, hpos⟩ := tendsto_nhdsWithin_iff.mp ht
  have hne : ∀ᶠ i in atTop, t i ≠ 0 := hpos.mono fun _ hi => ne_of_gt hi
  have hl := tendsto_scaled_increment (hF.hasStrictFDerivAt_fderiv one_ne_zero)
    tendsto_const_nhds ht₀ hne (tendsto_const_nhds (x := d))
  obtain ⟨w, hw, hwS⟩ := exists_lifted_sequence hx hb tendsto_const_nhds ht₀ hne hl hv hS
  exact mem_posTangentConeAt_of_tendsto ht hw hwS

/-- The second-order lift includes the curvature of `F` along the first-order direction. -/
theorem mem_secondOrderTangentSet_preimage_of_bound (hx : F x ∈ S) (hF : ContDiffAt ℝ 2 F x)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 x, ∀ b ∈ S, ∃ u : X, F u ∈ S ∧ ‖u - a‖ ≤ C * ‖F a - b‖)
    (hp : fderiv ℝ F x p + directionalSecond F x d ∈
      secondOrderTangentSet S (F x) (fderiv ℝ F x d)) :
    p ∈ secondOrderTangentSet (F ⁻¹' S) x d := by
  obtain ⟨t, ht, v, hv, hS⟩ := hp
  obtain ⟨ha, hs, hne⟩ := tendsto_parabolic_scales x d ht
  exact ⟨t, ht, exists_lifted_sequence hx hb ha hs hne
    (tendsto_parabolic_quotient hF d ht tendsto_const_nhds) hv hS⟩

/-- At a local minimum the second-order objective coefficient is nonnegative along
any feasible acceleration whose first-order direction is critical. -/
theorem isLocalMinOn_secondOrder_nonneg {f : X → ℝ} {T : Set X}
    (hmin : IsLocalMinOn f T x) (hf : ContDiffAt ℝ 2 f x) (hd : fderiv ℝ f x d = 0)
    (hp : p ∈ secondOrderTangentSet T x d) :
    0 ≤ fderiv ℝ f x p + directionalSecond f x d := by
  obtain ⟨t, ht, v, hv, hT⟩ := hp
  obtain ⟨hl, hs, _⟩ := tendsto_parabolic_scales x d ht
  have ha : Tendsto (fun i => x + t i • d + (t i ^ 2 / 2) • v i) atTop (𝓝 x) := by
    simpa using hl.add (hs.smul hv)
  apply ge_of_tendsto (tendsto_parabolic_quotient hf d ht hv)
  filter_upwards [(tendsto_nhdsWithin_iff.mpr ⟨ha, hT⟩).eventually hmin] with i hi
  rw [hd, smul_zero, add_zero, smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr hi)

end Optimlib
