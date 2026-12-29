/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.DirectionalJacobian
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Semismooth calculus

Composition with a smooth inner map gives a uniform remainder for every product
linearization. The directional test then proves semismoothness of the composite
without identifying its Clarke Jacobian with a family of products. For linear
combinations, bounds on short secants allow cancellation between nonsmooth terms.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set Topology
open scoped NNReal

namespace Optimlib

variable {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [NormedAddCommGroup G] {x d : E}

/-- Local Lipschitz bounds compose on a sufficiently small common neighborhood. -/
theorem LocallyLipschitzAt.comp {f : F → G} {g : E → F} (hf : LocallyLipschitzAt f (g x))
    (hg : LocallyLipschitzAt g x) : LocallyLipschitzAt (f ∘ g) x := by
  obtain ⟨K, s, hs, hK⟩ := hf
  have ht := hg.continuousAt.preimage_mem_nhds hs
  obtain ⟨L, t, ht', hL⟩ := hg
  exact ⟨K * L, _, inter_mem ht' ht, hK.comp (hL.mono inter_subset_left) (fun _ h => h.2)⟩

variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

section Smooth

variable {f : E → F}

private theorem fderiv_remainder (hf : ContDiffAt ℝ 1 f x) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ ε * ‖y - x‖ := by
  have hd := (hf.differentiableAt one_ne_zero).hasFDerivAt.isLittleO.def (half_pos hε)
  have hc := Metric.tendsto_nhds.mp (hf.continuousAt_fderiv one_ne_zero).tendsto _ (half_pos hε)
  filter_upwards [hd, hc] with y hy hy'
  rw [dist_comm, dist_eq_norm] at hy'
  apply (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ f x (y - x)) _).trans
  rw [← add_halves ε, add_mul]
  exact add_le_add hy (ContinuousLinearMap.le_of_opNorm_le _ hy'.le _)

private theorem fderiv_remainder_quadratic (hf : ContDiffAt ℝ 1 f x)
    (hl : LocallyLipschitzAt (fderiv ℝ f) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ‖f y - f x - fderiv ℝ f y (y - x)‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨K, s, hs, hK⟩ := hl
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hs (hf.eventually (by simp)))
  refine ⟨K + 1, by positivity, ?_⟩
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  have hseg := (convex_ball x r).segment_subset (Metric.mem_ball_self hr) hy
  have hd (z) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ f z :=
    (hb (hseg hz)).2.differentiableAt one_ne_zero
  have hbound (z) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f y‖ ≤ (K : ℝ) * ‖y - x‖ := by
    refine (hK.norm_sub_le (hb (hseg hz)).1 (hb hy).1).trans
      (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
    rw [norm_sub_rev y x]
    exact norm_sub_le_of_mem_segment ((segment_symm ℝ x y) ▸ hz)
  refine ((convex_segment x y).norm_image_sub_le_of_norm_fderiv_le' hd hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)).trans ?_
  rw [mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (sq_nonneg _)

/-- Every `C¹` map is semismooth. -/
theorem semismoothAt_of_contDiffAt (hf : ContDiffAt ℝ 1 f x) : SemismoothAt f x := by
  refine SemismoothAt.of_fderiv hf.exists_lipschitzOnWith
    (fun d => ⟨_, hasRightDerivative_fderiv (hf.differentiableAt one_ne_zero) d⟩) ?_
  exact fun ε hε => (fderiv_remainder hf ε hε).mono fun _ hy _ => hy

/-- A locally Lipschitz derivative gives the strong form, with a quadratic error. -/
theorem stronglySemismoothAt_of_contDiffAt (hf : ContDiffAt ℝ 1 f x)
    (hl : LocallyLipschitzAt (fderiv ℝ f) x) : StronglySemismoothAt f x := by
  obtain ⟨C, hC, hb⟩ := fderiv_remainder_quadratic hf hl
  exact StronglySemismoothAt.of_fderiv hf.exists_lipschitzOnWith
    (semismoothAt_of_contDiffAt hf).directional ⟨C, hC, hb.mono fun _ hy _ => hy⟩

end Smooth

section Composition

variable {f : F → G} {g : E → F} {u : F} {v : G}

/-- The two paths differ by `o(t)`. Thus the composite has a right derivative exactly
when the outer map has that derivative along the velocity of the inner map. -/
theorem hasRightDerivative_comp_iff (hg : HasRightDerivative g x d u)
    (hl : LocallyLipschitzAt f (g x)) :
    HasRightDerivative (f ∘ g) x d v ↔ HasRightDerivative f (g x) u v := by
  obtain ⟨K, s, hs, hK⟩ := hl
  let w (t : ℝ) := t⁻¹ • (g (x + t • d) - g x)
  have hw : Tendsto w (𝓝[>] 0) (𝓝 u) := hg
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hw' : Tendsto (fun t => g x + t • w t) (𝓝[>] 0) (𝓝 (g x)) := by
    simpa using (ht.smul hw).const_add (g x)
  have hu : Tendsto (fun t : ℝ => g x + t • u) (𝓝[>] 0) (𝓝 (g x)) := by
    simpa using (ht.smul (tendsto_const_nhds (x := u))).const_add (g x)
  have hb : Tendsto (fun t : ℝ => dist (t⁻¹ • (f (g (x + t • d)) - f (g x)))
      (t⁻¹ • (f (g x + t • u) - f (g x)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun t => (K : ℝ) * dist (w t) u) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_iff_dist_tendsto_zero.mp hw).const_mul (K : ℝ)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc
      (.of_forall fun _ => dist_nonneg)
    filter_upwards [eventually_mem_nhdsWithin, hw'.eventually hs, hu.eventually hs] with
      t (ht : 0 < t) h₁ h₂
    have he : g x + t • w t = g (x + t • d) := by
      simp [w, smul_inv_smul₀ ht.ne']
    rw [← he, dist_smul₀, dist_sub_right, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr ht.ne')]
    simpa only [dist_add_left, dist_smul₀, mul_left_comm (K : ℝ)] using hK.dist_le_mul _ h₁ _ h₂
  constructor
  · exact fun h => Tendsto.congr_dist h hb
  · intro h
    apply Tendsto.congr_dist h
    exact hb.congr fun t => dist_comm _ _

private theorem comp_remainder_le {a b : G} {c e : F} {K r s : ℝ} (V : F →L[ℝ] G)
    (hV : ‖V‖ ≤ K) (hf : ‖a - b - V c‖ ≤ r) (hg : ‖c - e‖ ≤ s) :
    ‖a - b - V e‖ ≤ r + K * s := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V c) _).trans
  rw [← map_sub]
  exact add_le_add hf ((V.le_of_opNorm_le hV _).trans
    (mul_le_mul_of_nonneg_left hg ((norm_nonneg _).trans hV)))

/-- Every product with a Clarke linearization of the outer map gives a uniform
first-order remainder when the inner map is `C¹`. -/
theorem SemismoothAt.comp_remainder (hf : SemismoothAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f (g y),
      ‖f (g y) - f (g x) - V (fderiv ℝ g y (y - x))‖ ≤ ε * ‖y - x‖ := by
  obtain ⟨K, s, hs, hK⟩ := hf.lipschitz
  obtain ⟨L, t, ht, hL⟩ := hg.exists_lipschitzOnWith
  intro ε hε
  let δ := ε / ((L : ℝ) + K + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hg.continuousAt.eventually (hf.remainder δ hδ),
    hg.continuousAt.eventually (eventually_clarkeJacobian_norm_le hK hs),
    fderiv_remainder hg δ hδ, ht] with y hf' hV hg' hy V hmem
  have he := (hf' V hmem).trans (mul_le_mul_of_nonneg_left
    (hL.norm_sub_le hy (mem_of_mem_nhds ht)) hδ.le)
  refine (comp_remainder_le V (hV V hmem) he hg').trans ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul, mul_comm (K : ℝ), ← mul_add]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left (lt_add_one _).le hδ.le).trans_eq
    (div_mul_cancel₀ _ (by positivity))

/-- A locally Lipschitz derivative of the inner map and a strong outer estimate
give a quadratic remainder for the whole product family. -/
theorem StronglySemismoothAt.comp_remainder (hf : StronglySemismoothAt f (g x))
    (hg : ContDiffAt ℝ 1 g x) (hl : LocallyLipschitzAt (fderiv ℝ g) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y in 𝓝 x, ∀ V ∈ clarkeJacobian f (g y),
      ‖f (g y) - f (g x) - V (fderiv ℝ g y (y - x))‖ ≤ C * ‖y - x‖ ^ 2 := by
  obtain ⟨K, s, hs, hK⟩ := hf.lipschitz
  obtain ⟨L, t, ht, hL⟩ := hg.exists_lipschitzOnWith
  obtain ⟨C, hC, hb⟩ := hf.quadratic
  obtain ⟨D, hD, hd⟩ := fderiv_remainder_quadratic hg hl
  refine ⟨C * (L : ℝ) ^ 2 + K * D + 1, by positivity, ?_⟩
  filter_upwards [hg.continuousAt.eventually hb,
    hg.continuousAt.eventually (eventually_clarkeJacobian_norm_le hK hs), hd, ht] with
    y hf' hV hg' hy V hmem
  have he := (hf' V hmem).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hL.norm_sub_le hy (mem_of_mem_nhds ht)) 2) hC.le)
  refine (comp_remainder_le V (hV V hmem) he hg').trans ?_
  rw [mul_pow, ← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (sq_nonneg _)

private theorem comp_directional (hf : SemismoothAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    RightDifferentiableAt (f ∘ g) x := by
  intro d
  obtain ⟨v, hv⟩ := hf.directional (fderiv ℝ g x d)
  exact ⟨v, (hasRightDerivative_comp_iff
    (hasRightDerivative_fderiv (hg.differentiableAt one_ne_zero) d) hf.lipschitz).mpr hv⟩

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G]

private theorem fderiv_comp_action (hf : SemismoothAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (f ∘ g) y → ∃ V ∈ clarkeJacobian f (g y),
      V (fderiv ℝ g y (y - x)) = fderiv ℝ (f ∘ g) y (y - x) := by
  filter_upwards [hg.eventually (by simp), hg.continuousAt.eventually hf.lipschitz.eventually]
    with y hy hl hd
  have hv := (hasRightDerivative_comp_iff
    (hasRightDerivative_fderiv (hy.differentiableAt one_ne_zero) (y - x)) hl).mp
    (hasRightDerivative_fderiv hd _)
  exact hv.exists_mem_clarkeJacobian hl

/-- The composite itself is semismooth. Only the action on the displacement needs
to agree with a product; arbitrary products need not be Clarke selections. -/
theorem SemismoothAt.comp_contDiffAt (hf : SemismoothAt f (g x)) (hg : ContDiffAt ℝ 1 g x) :
    SemismoothAt (f ∘ g) x := by
  refine SemismoothAt.of_fderiv (hf.lipschitz.comp hg.exists_lipschitzOnWith)
    (comp_directional hf hg) fun ε hε => ?_
  filter_upwards [hf.comp_remainder hg ε hε, fderiv_comp_action hf hg] with y hy ha hd
  obtain ⟨V, hV, he⟩ := ha hd
  rw [← he]
  exact hy V hV

/-- Strong semismoothness is preserved by a `C¹` inner map with locally Lipschitz derivative. -/
theorem StronglySemismoothAt.comp_contDiffAt (hf : StronglySemismoothAt f (g x))
    (hg : ContDiffAt ℝ 1 g x) (hl : LocallyLipschitzAt (fderiv ℝ g) x) :
    StronglySemismoothAt (f ∘ g) x := by
  obtain ⟨C, hC, hb⟩ := hf.comp_remainder hg hl
  refine StronglySemismoothAt.of_fderiv (hf.lipschitz.comp hg.exists_lipschitzOnWith)
    (comp_directional hf.semismoothAt hg) ⟨C, hC, ?_⟩
  filter_upwards [hb, fderiv_comp_action hf.semismoothAt hg] with y hy ha hd
  obtain ⟨V, hV, he⟩ := ha hd
  rw [← he]
  exact hy V hV

end Composition

section LinearCombination

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E → F} {g : E → G} {ρ : ℝ}

omit [NormedSpace ℝ E] in
private theorem locallyLipschitzAt_linearCombination (hf : LocallyLipschitzAt f x)
    (hg : LocallyLipschitzAt g x) (A : F →L[ℝ] H) (B : G →L[ℝ] H) :
    LocallyLipschitzAt (fun z => A (f z) + B (g z)) x := by
  obtain ⟨K, s, hs, hK⟩ := hf
  obtain ⟨L, t, ht, hL⟩ := hg
  exact ⟨_, _, inter_mem hs ht,
    (A.lipschitzWith.comp_lipschitzOnWith (hK.mono inter_subset_left)).add
      (B.lipschitzWith.comp_lipschitzOnWith (hL.mono inter_subset_right))⟩

private theorem rightDifferentiableAt_linearCombination (hf : RightDifferentiableAt f x)
    (hg : RightDifferentiableAt g x) (A : F →L[ℝ] H) (B : G →L[ℝ] H) :
    RightDifferentiableAt (fun z => A (f z) + B (g z)) x := by
  intro d
  obtain ⟨v, hv⟩ := hf d
  obtain ⟨w, hw⟩ := hg d
  refine ⟨A v + B w, ?_⟩
  apply (((A.continuous.tendsto v).comp hv).add ((B.continuous.tendsto w).comp hw)).congr
  intro t
  simp only [Function.comp_apply, map_smul, map_sub, add_sub_add_comm, smul_add]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A strict ball bound on Jacobian actions at `x` gives a closed ball bound on
all sufficiently short positive secants, even if a directional derivative is absent. -/
theorem eventually_slope_bound_of_clarkeJacobian (hl : LocallyLipschitzAt f x)
    {a : F} {r : ℝ} (h : ∀ V ∈ clarkeJacobian f x, ‖a - V d‖ < r) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖a - t⁻¹ • (f (x + t • d) - f x)‖ ≤ r := by
  obtain ⟨K, s, hs, hK⟩ := hl
  let T := {V : E →L[ℝ] F | ‖a - V d‖ < r}
  have ho : IsOpen T := isOpen_lt
    (continuous_const.sub (continuous_id.clm_apply continuous_const)).norm continuous_const
  have he := (upperHemicontinuousAt_bJacobian hK hs).forall_isOpen T ho
    (fun V hV => h V (bJacobian_subset_clarkeJacobian f x hV))
  obtain ⟨δ, hδ, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem hs he)
  have hL : LipschitzOnWith K f (Metric.ball x δ) := hK.mono fun _ hy => (hB hy).1
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => x + t • d) (𝓝[>] 0) (𝓝 x) := by
    simpa using (ht.smul (tendsto_const_nhds (x := d))).const_add x
  filter_upwards [eventually_mem_nhdsWithin, hu.eventually (Metric.ball_mem_nhds x hδ)]
    with t (ht : 0 < t) hx
  obtain ⟨ℓ, hℓ, heq⟩ := exists_dual_vector'' ℝ (t⁻¹ • (f (x + t • d) - f x) - a)
  rw [RCLike.ofReal_real_eq_id, id_eq] at heq
  rw [norm_sub_rev, ← heq, map_sub, map_smul, smul_eq_mul,
    sub_le_iff_le_add, inv_mul_le_iff₀ ht]
  apply linear_increment_le_of_fderiv_le hL Metric.isOpen_ball (convex_ball _ _)
    (Metric.mem_ball_self hδ) hx
  intro y hy hd
  have hb : ‖a - fderiv ℝ f y d‖ < r := (hB hy).2 (fderiv_mem_bJacobian hd)
  rw [map_smul, map_smul, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [← sub_le_iff_le_add, ← map_sub]
  refine (le_abs_self _).trans ((ℓ.le_of_opNorm_le hℓ _).trans ?_)
  rw [one_mul, norm_sub_rev]
  exact hb.le

variable [FiniteDimensional ℝ G]

-- The derivative of a sum can exist without either summand having a derivative.
-- Pass to the limit only after adding the two secants, at a common step.
private theorem linearCombination_bound (hf : LocallyLipschitzAt f x)
    (hg : LocallyLipschitzAt g x) (A : F →L[ℝ] H) (B : G →L[ℝ] H)
    {a : F} {b : G} {r s : ℝ} {v : H}
    (hr : ∀ V ∈ clarkeJacobian f x, ‖a - V d‖ ≤ r)
    (hs : ∀ W ∈ clarkeJacobian g x, ‖b - W d‖ ≤ s)
    (hv : HasRightDerivative (fun z => A (f z) + B (g z)) x d v) :
    ‖A a + B b - v‖ ≤ ‖A‖ * r + ‖B‖ * s := by
  have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε => ‖A‖ * (r + ε) + ‖B‖ * (s + ε)) (𝓝[>] 0)
      (𝓝 (‖A‖ * r + ‖B‖ * s)) := by
    simpa using ((hε.const_add r).const_mul ‖A‖).add ((hε.const_add s).const_mul ‖B‖)
  apply ge_of_tendsto hlim
  filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
  apply le_of_tendsto ((tendsto_const_nhds.sub hv).norm)
  filter_upwards [eventually_slope_bound_of_clarkeJacobian hf
      (fun V hV => (hr V hV).trans_lt (lt_add_of_pos_right _ hε)),
    eventually_slope_bound_of_clarkeJacobian hg
      (fun W hW => (hs W hW).trans_lt (lt_add_of_pos_right _ hε))] with t ht hu
  rw [add_sub_add_comm (A _) (B _) (A _) (B _), smul_add, add_sub_add_comm,
    ← map_sub, ← map_sub B, ← map_smul, ← map_smul B, ← map_sub, ← map_sub B]
  exact (norm_add_le _ _).trans (add_le_add
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
    ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left hu (norm_nonneg _))))

/-- Linear combinations with fixed continuous linear coefficients preserve semismoothness. -/
theorem SemismoothAt.linearCombination (hf : SemismoothAt f x) (hg : SemismoothAt g x)
    (A : F →L[ℝ] H) (B : G →L[ℝ] H) : SemismoothAt (fun z => A (f z) + B (g z)) x := by
  refine SemismoothAt.of_fderiv
    (locallyLipschitzAt_linearCombination hf.lipschitz hg.lipschitz A B)
    (rightDifferentiableAt_linearCombination hf.directional hg.directional A B) fun ε hε => ?_
  let δ := ε / (‖A‖ + ‖B‖ + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hf.lipschitz.eventually, hg.lipschitz.eventually,
    hf.remainder δ hδ, hg.remainder δ hδ] with y hf' hg' hf'' hg'' hd
  rw [add_sub_add_comm, ← map_sub, ← map_sub B]
  refine (linearCombination_bound hf' hg' A B hf'' hg'' (hasRightDerivative_fderiv hd _)).trans ?_
  rw [← add_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_right (lt_add_one _).le hδ.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

/-- A common positive order is preserved under linear combinations. -/
theorem SemismoothOrderAt.linearCombination (hf : SemismoothOrderAt f x ρ)
    (hg : SemismoothOrderAt g x ρ) (A : F →L[ℝ] H) (B : G →L[ℝ] H) :
    SemismoothOrderAt (fun z => A (f z) + B (g z)) x ρ := by
  obtain ⟨C, hC, hc⟩ := hf.remainder
  obtain ⟨D, hD, hd⟩ := hg.remainder
  refine SemismoothOrderAt.of_fderiv hf.pos
    (locallyLipschitzAt_linearCombination hf.lipschitz hg.lipschitz A B)
    (rightDifferentiableAt_linearCombination hf.directional hg.directional A B)
    ⟨‖A‖ * C + ‖B‖ * D + 1, by positivity, ?_⟩
  filter_upwards [hf.lipschitz.eventually, hg.lipschitz.eventually, hc, hd]
    with y hf' hg' hf'' hg'' hdy
  rw [add_sub_add_comm, ← map_sub, ← map_sub B]
  refine (linearCombination_bound hf' hg' A B hf'' hg'' (hasRightDerivative_fderiv hdy _)).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le (Real.rpow_nonneg (norm_nonneg _) _)

end LinearCombination

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] {f g : E → F} {ρ : ℝ}

/-- Pointwise addition preserves semismoothness. -/
theorem SemismoothAt.add (hf : SemismoothAt f x) (hg : SemismoothAt g x) :
    SemismoothAt (fun y => f y + g y) x :=
  hf.linearCombination hg (ContinuousLinearMap.id ℝ F) (ContinuousLinearMap.id ℝ F)

/-- Pointwise addition preserves any common positive order. -/
theorem SemismoothOrderAt.add (hf : SemismoothOrderAt f x ρ) (hg : SemismoothOrderAt g x ρ) :
    SemismoothOrderAt (fun y => f y + g y) x ρ :=
  hf.linearCombination hg (ContinuousLinearMap.id ℝ F) (ContinuousLinearMap.id ℝ F)

/-- Pointwise subtraction preserves semismoothness. -/
theorem SemismoothAt.sub (hf : SemismoothAt f x) (hg : SemismoothAt g x) :
    SemismoothAt (fun y => f y - g y) x := by
  simp only [sub_eq_add_neg]
  exact hf.linearCombination hg (ContinuousLinearMap.id ℝ F) (-ContinuousLinearMap.id ℝ F)

/-- Pointwise subtraction preserves any common positive order. -/
theorem SemismoothOrderAt.sub (hf : SemismoothOrderAt f x ρ) (hg : SemismoothOrderAt g x ρ) :
    SemismoothOrderAt (fun y => f y - g y) x ρ := by
  simp only [sub_eq_add_neg]
  exact hf.linearCombination hg (ContinuousLinearMap.id ℝ F) (-ContinuousLinearMap.id ℝ F)

/-- Multiplication by a fixed scalar preserves semismoothness. -/
theorem SemismoothAt.const_smul (hf : SemismoothAt f x) (c : ℝ) :
    SemismoothAt (fun y => c • f y) x := by
  simpa using hf.linearCombination hf (c • ContinuousLinearMap.id ℝ F) 0

/-- Multiplication by a fixed scalar preserves any positive order. -/
theorem SemismoothOrderAt.const_smul (hf : SemismoothOrderAt f x ρ) (c : ℝ) :
    SemismoothOrderAt (fun y => c • f y) x ρ := by
  simpa using hf.linearCombination hf (c • ContinuousLinearMap.id ℝ F) 0

end Optimlib
