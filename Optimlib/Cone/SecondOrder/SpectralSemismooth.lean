/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.DirectionalJacobian
public import Optimlib.Cone.SecondOrder.SpectralSemismoothEstimate
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-!
# Semismoothness of SOC spectral maps

The scalar estimates transfer at the two spectral values, with order capped
at one because the moving frame contributes a quadratic error. For the
converse, restrict the map to a line and use the directional remainder test.

The global statements correspond to Chen, Chen and Tseng (2004), Proposition 7.
The pointwise equivalences also cover the scalar ray.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Metric NormedSpace Set
open scoped Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

variable {f : ℝ → ℝ} {x : WithLp 2 (ℝ × E)}

/-- Local Lipschitz continuity transfers from the two spectral values. -/
theorem locallyLipschitzAt_socSpectralMap
    (hmin : LocallyLipschitzAt f (socLambdaMin x))
    (hmax : LocallyLipschitzAt f (socLambdaMax x)) :
    LocallyLipschitzAt (socSpectralMap f) x := by
  obtain ⟨_, _, hs, h₁⟩ := hmin
  obtain ⟨_, _, ht, h₂⟩ := hmax
  exact exists_lipschitzOnWith_socSpectralMap h₁ hs h₂ ht

private theorem rightDifferentiableAt_weighted {φ : V → ℝ} {g : V → V}
    (hφ : DifferentiableAt ℝ φ x) (hg : DifferentiableAt ℝ g x)
    (hl : LocallyLipschitzAt f (φ x)) (hd : RightDifferentiableAt f (φ x)) :
    RightDifferentiableAt ((f ∘ φ) • g) x := by
  intro d
  obtain ⟨v, hv⟩ := hd (fderiv ℝ φ x d)
  have hc : HasRightDerivative (f ∘ φ) x d v := by
    have ht := tendsto_id.prodMk (hasRightDerivative_fderiv hφ d)
    apply ((hv.hadamard hl).comp ht).congr'
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [Function.comp_apply, id_eq, smul_inv_smul₀ ht.ne', add_sub_cancel]
  have h := (hasRightDerivative_iff.mp hc).smul
    (hasRightDerivative_iff.mp (hasRightDerivative_fderiv hg d))
  exact ⟨_, hasRightDerivative_iff.mpr h⟩

/-- On the axis, apply the two scalar right derivatives in the frame of
the displacement. The displacement can itself be axial. -/
theorem hasRightDerivative_socSpectralMap_axis (hx : x.snd = 0)
    {d : V} {a b : ℝ} (ha : HasRightDerivative f x.fst (socLambdaMin d) a)
    (hb : HasRightDerivative f x.fst (socLambdaMax d) b) :
    HasRightDerivative (socSpectralMap f) x d
      (a • socFrameMin (normalize d.snd) + b • socFrameMax (normalize d.snd)) := by
  have h := (Tendsto.smul ha (tendsto_const_nhds (x := socFrameMin (normalize d.snd)))).add
    (Tendsto.smul hb (tendsto_const_nhds (x := socFrameMax (normalize d.snd))))
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [socSpectralMap_axis_add_smul f hx d ht, socSpectralMap_of_snd_eq_zero f x hx,
    ← socFrame_eq_weights (normalize d.snd)]
  simp only [smul_eq_mul]
  module

/-- Local Lipschitz continuity makes the scalar right derivatives stable
under motion of the spectral values off the axis. -/
theorem rightDifferentiableAt_socSpectralMap
    (hl₁ : LocallyLipschitzAt f (socLambdaMin x))
    (hl₂ : LocallyLipschitzAt f (socLambdaMax x))
    (hd₁ : RightDifferentiableAt f (socLambdaMin x))
    (hd₂ : RightDifferentiableAt f (socLambdaMax x)) :
    RightDifferentiableAt (socSpectralMap f) x := by
  intro d
  by_cases hx : x.snd = 0
  · have h : RightDifferentiableAt f x.fst := by simpa [socLambdaMin, hx] using hd₁
    obtain ⟨a, ha⟩ := h (socLambdaMin d)
    obtain ⟨b, hb⟩ := h (socLambdaMax d)
    exact ⟨_, hasRightDerivative_socSpectralMap_axis hx ha hb⟩
  obtain ⟨hp, hq, hu, hv⟩ := contDiffAt_socSpectralData hx (n := 1)
  obtain ⟨a, ha⟩ := rightDifferentiableAt_weighted (hp.differentiableAt one_ne_zero)
    (hu.differentiableAt one_ne_zero) hl₁ hd₁ d
  obtain ⟨b, hb⟩ := rightDifferentiableAt_weighted (hq.differentiableAt one_ne_zero)
    (hv.differentiableAt one_ne_zero) hl₂ hd₂ d
  exact ⟨a + b, hasRightDerivative_iff.mpr
    ((hasRightDerivative_iff.mp ha).add (hasRightDerivative_iff.mp hb))⟩

private theorem spectral_rpow_bound
    (hl₁ : LocallyLipschitzAt f (socLambdaMin x))
    (hl₂ : LocallyLipschitzAt f (socLambdaMax x))
    {p A B : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ᶠ t in 𝓝 (socLambdaMin x), ∀ D ∈ clarkeJacobian f t,
      ‖f t - f (socLambdaMin x) - D (t - socLambdaMin x)‖ ≤ A * ‖t - socLambdaMin x‖ ^ p)
    (hb : ∀ᶠ t in 𝓝 (socLambdaMax x), ∀ D ∈ clarkeJacobian f t,
      ‖f t - f (socLambdaMax x) - D (t - socLambdaMax x)‖ ≤ B * ‖t - socLambdaMax x‖ ^ p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (socSpectralMap f) y →
      ‖socSpectralMap f y - socSpectralMap f x - fderiv ℝ (socSpectralMap f) y (y - x)‖ ≤
        (A + B) * 2 ^ p * ‖y - x‖ ^ p + C * ‖y - x‖ ^ 2 := by
  obtain ⟨_, _, hs, h₁⟩ := hl₁
  obtain ⟨_, _, ht, h₂⟩ := hl₂
  obtain ⟨C, hC, hc⟩ := socSpectralMap_fderiv_remainder h₁ hs h₂ ht
  refine ⟨C, hC, ?_⟩
  filter_upwards [hc, (lipschitzWith_socLambdaMin.continuous.tendsto x).eventually ha,
    (lipschitzWith_socLambdaMax.continuous.tendsto x).eventually hb] with y hy ha' hb' hd
  have hm := ha' _ (bJacobian_subset_clarkeJacobian _ _ (fderiv_mem_bJacobian
    (differentiableAt_of_socSpectralMap hd (.inl rfl))))
  have hM := hb' _ (bJacobian_subset_clarkeJacobian _ _ (fderiv_mem_bJacobian
    (differentiableAt_of_socSpectralMap hd (.inr rfl))))
  have hpow {φ : V → ℝ} (hφ : LipschitzWith 2 φ) :
      ‖φ y - φ x‖ ^ p ≤ 2 ^ p * ‖y - x‖ ^ p := by
    rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
    exact Real.rpow_le_rpow (norm_nonneg _) (by simpa using hφ.norm_sub_le y x) hp
  refine (hy hd).trans (add_le_add ?_ le_rfl)
  rw [mul_assoc, add_mul]
  exact add_le_add (hm.trans (mul_le_mul_of_nonneg_left (hpow lipschitzWith_socLambdaMin) hA))
    (hM.trans (mul_le_mul_of_nonneg_left (hpow lipschitzWith_socLambdaMax) hB))

/-- Scalar semismoothness at the two values suffices for the whole SOC map. -/
theorem semismoothAt_socSpectralMap (hmin : SemismoothAt f (socLambdaMin x))
    (hmax : SemismoothAt f (socLambdaMax x)) : SemismoothAt (socSpectralMap f) x := by
  refine SemismoothAt.of_fderiv (locallyLipschitzAt_socSpectralMap hmin.lipschitz hmax.lipschitz)
    (rightDifferentiableAt_socSpectralMap hmin.lipschitz hmax.lipschitz
      hmin.directional hmax.directional) ?_
  intro ε hε
  have h : 0 < ε / 8 := by positivity
  obtain ⟨C, _, hc⟩ := spectral_rpow_bound hmin.lipschitz hmax.lipschitz zero_le_one h.le h.le
    (by simpa only [Real.rpow_one] using hmin.remainder _ h)
    (by simpa only [Real.rpow_one] using hmax.remainder _ h)
  have ht : Tendsto (fun y => C * ‖y - x‖) (𝓝 x) (𝓝 0) := by
    simpa using (((tendsto_id (x := 𝓝 x)).sub (tendsto_const_nhds (x := x))).norm.const_mul C)
  filter_upwards [hc, ht.eventually_lt_const (half_pos hε)] with y hy hsmall hd
  refine (hy hd).trans ?_
  rw [Real.rpow_one, Real.rpow_one, sq, ← mul_assoc C, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Transfer positive order at the two values. The moving frames limit the
guaranteed order to one; no loss occurs for `0 < ρ ≤ 1`. -/
theorem semismoothOrderAt_socSpectralMap {ρ : ℝ} (hmin : SemismoothOrderAt f (socLambdaMin x) ρ)
    (hmax : SemismoothOrderAt f (socLambdaMax x) ρ) :
    SemismoothOrderAt (socSpectralMap f) x (min 1 ρ) := by
  have hρ := lt_min zero_lt_one hmin.pos
  refine SemismoothOrderAt.of_fderiv hρ
    (locallyLipschitzAt_socSpectralMap hmin.lipschitz hmax.lipschitz)
    (rightDifferentiableAt_socSpectralMap hmin.lipschitz hmax.lipschitz
      hmin.directional hmax.directional) ?_
  obtain ⟨A, hA, ha⟩ := (hmin.mono hρ (min_le_right _ _)).remainder
  obtain ⟨B, hB, hb⟩ := (hmax.mono hρ (min_le_right _ _)).remainder
  obtain ⟨C, hC, hc⟩ := spectral_rpow_bound hmin.lipschitz hmax.lipschitz
    (add_nonneg zero_le_one hρ.le) hA.le hB.le ha hb
  refine ⟨(A + B) * 2 ^ (1 + min 1 ρ) + C, by positivity, ?_⟩
  filter_upwards [hc, ball_mem_nhds x zero_lt_one] with y hy hsmall hd
  rw [mem_ball, dist_eq_norm] at hsmall
  rw [add_mul]
  refine (hy hd).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hC))
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge_of_imp (norm_nonneg _) hsmall.le
    (by linarith [min_le_left (1 : ℝ) ρ]) (by norm_num)

section Slice

variable {a : ℝ} {u : WithLp 2 (ℝ × E)}
  (h : ∀ t : ℝ, socSpectralMap f (x + (t - a) • u) = socSpectralMap f x + (f t - f a) • u)

private theorem slice_tendsto (x u : V) (a : ℝ) :
    Tendsto (fun t : ℝ => x + (t - a) • u) (𝓝 a) (𝓝 x) := by
  simpa using (((tendsto_id (x := 𝓝 a)).sub_const a).smul
    (tendsto_const_nhds (x := u))).const_add x

omit [InnerProductSpace ℝ E] in
private theorem norm_pos_of_fst_ne_zero (hu : u.fst ≠ 0) : 0 < ‖u‖ :=
  (norm_pos_iff.mpr hu).trans_le (WithLp.norm_fst_le ℝ _)

include h

private theorem lipschitz_slice (hu : u.fst ≠ 0) (hl : LocallyLipschitzAt (socSpectralMap f) x) :
    LocallyLipschitzAt f a := by
  obtain ⟨K, U, hU, hK⟩ := hl
  refine ⟨K, (fun t : ℝ => x + (t - a) • u) ⁻¹' U, (slice_tendsto x u a) hU,
    lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro b hb c hc
  have hh := hK.norm_sub_le hb hc
  simp only [h, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right,
    norm_smul, ← mul_assoc] at hh
  exact (mul_le_mul_iff_left₀ (norm_pos_of_fst_ne_zero hu)).mp hh

private theorem rightDifferentiable_slice (hu : u.fst ≠ 0)
    (hd : RightDifferentiableAt (socSpectralMap f) x) : RightDifferentiableAt f a := by
  intro d
  obtain ⟨v, hv⟩ := hd (d • u)
  refine ⟨v.fst / u.fst, ?_⟩
  apply ((((WithLp.continuous_fst 2 ℝ E).tendsto v).comp hv).div_const u.fst).congr
  intro t
  have ht : socSpectralMap f (x + t • d • u) =
      socSpectralMap f x + (f (a + t • d) - f a) • u := by
    simpa only [add_sub_cancel_left, smul_assoc] using h (a + t • d)
  rw [Function.comp_apply, ht, add_sub_cancel_left, ← smul_assoc, WithLp.smul_fst,
    smul_eq_mul, mul_div_cancel_right₀ _ hu]

private theorem remainder_slice {r : ℝ → ℝ}
    (hr : ∀ᶠ y in 𝓝 x, ∀ v, HasRightDerivative (socSpectralMap f) y (y - x) v →
      ‖socSpectralMap f y - socSpectralMap f x - v‖ ≤ r ‖y - x‖) :
    ∀ᶠ b in 𝓝 a, ∀ v, HasRightDerivative f b (b - a) v →
      ‖f b - f a - v‖ * ‖u‖ ≤ r (‖b - a‖ * ‖u‖) := by
  filter_upwards [(slice_tendsto x u a).eventually hr] with b hb v hv
  have hd : HasRightDerivative (socSpectralMap f) (x + (b - a) • u)
      (x + (b - a) • u - x) (v • u) := by
    apply (Tendsto.smul hv (tendsto_const_nhds (x := u))).congr
    intro t
    rw [add_sub_cancel_left, add_assoc, ← smul_assoc, ← add_smul,
      ← add_sub_right_comm, h, h, add_sub_add_left_eq_sub, ← sub_smul,
      sub_sub_sub_cancel_right, smul_assoc]
  simpa only [h, add_sub_cancel_left, ← sub_smul, norm_smul] using hb _ hd

end Slice

variable [FiniteDimensional ℝ E]

private theorem semismoothAt_slice (hf : SemismoothAt (socSpectralMap f) x) {a : ℝ}
    (ha : a = socLambdaMin x ∨ a = socLambdaMax x) : SemismoothAt f a := by
  obtain ⟨u, hu, _, h⟩ := exists_socSpectralMap_slice f ha
  refine (semismoothAt_iff_rightDerivative (lipschitz_slice h hu hf.lipschitz)
    (rightDifferentiable_slice h hu hf.directional)).mpr ?_
  intro ε hε
  have hr := (semismoothAt_iff_rightDerivative hf.lipschitz hf.directional).mp hf ε hε
  filter_upwards [remainder_slice h (r := fun t => ε * t) hr] with b hb v hv
  apply (mul_le_mul_iff_left₀ (norm_pos_of_fst_ne_zero hu)).mp
  rw [mul_assoc]
  exact hb v hv

private theorem stronglySemismoothAt_slice (hf : StronglySemismoothAt (socSpectralMap f) x)
    {a : ℝ} (ha : a = socLambdaMin x ∨ a = socLambdaMax x) : StronglySemismoothAt f a := by
  obtain ⟨u, hu, hu', h⟩ := exists_socSpectralMap_slice f ha
  refine (stronglySemismoothAt_iff_rightDerivative (lipschitz_slice h hu hf.lipschitz)
    (rightDifferentiable_slice h hu hf.directional)).mpr ?_
  obtain ⟨C, hC, hr⟩ :=
    (stronglySemismoothAt_iff_rightDerivative hf.lipschitz hf.directional).mp hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [remainder_slice h (r := fun t => C * t ^ 2) hr] with b hb v hv
  apply (mul_le_mul_iff_left₀ (norm_pos_of_fst_ne_zero hu)).mp
  refine (hb v hv).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (norm_nonneg _) hu' (by decide))
    (by positivity)

/-- Pointwise semismoothness is equivalent to scalar semismoothness at
both spectral values, without any hypotheses away from those values. -/
theorem semismoothAt_socSpectralMap_iff : SemismoothAt (socSpectralMap f) x ↔
    SemismoothAt f (socLambdaMin x) ∧ SemismoothAt f (socLambdaMax x) :=
  ⟨fun h => ⟨semismoothAt_slice h (.inl rfl), semismoothAt_slice h (.inr rfl)⟩,
    fun h => semismoothAt_socSpectralMap h.1 h.2⟩

/-- The local equivalence also holds for the quadratic error bound. -/
theorem stronglySemismoothAt_socSpectralMap_iff : StronglySemismoothAt (socSpectralMap f) x ↔
    StronglySemismoothAt f (socLambdaMin x) ∧ StronglySemismoothAt f (socLambdaMax x) := by
  refine ⟨fun h => ⟨stronglySemismoothAt_slice h (.inl rfl),
    stronglySemismoothAt_slice h (.inr rfl)⟩, fun h => ?_⟩
  simpa only [min_self] using semismoothOrderAt_socSpectralMap h.1 h.2

/-- Global semismoothness transfers in both directions. -/
theorem semismooth_socSpectralMap_iff :
    (∀ x : V, SemismoothAt (socSpectralMap f) x) ↔ ∀ a, SemismoothAt f a := by
  refine ⟨fun h a => ?_, fun h x => semismoothAt_socSpectralMap (h _) (h _)⟩
  simpa [socLambdaMin] using
    (semismoothAt_socSpectralMap_iff.mp (h (WithLp.toLp 2 (a, 0)))).1

omit [FiniteDimensional ℝ E] in
/-- A globally order-`ρ` scalar function gives an SOC map of order
`min 1 ρ` at every point. The constants may depend on the point. -/
theorem semismoothOrder_socSpectralMap {ρ : ℝ} (h : ∀ a, SemismoothOrderAt f a ρ) (x : V) :
    SemismoothOrderAt (socSpectralMap f) x (min 1 ρ) :=
  semismoothOrderAt_socSpectralMap (h _) (h _)

/-- Global strong semismoothness transfers in both directions. -/
theorem stronglySemismooth_socSpectralMap_iff :
    (∀ x : V, StronglySemismoothAt (socSpectralMap f) x) ↔ ∀ a, StronglySemismoothAt f a := by
  refine ⟨fun h a => ?_, fun h x => stronglySemismoothAt_socSpectralMap_iff.mpr ⟨h _, h _⟩⟩
  simpa [socLambdaMin] using
    (stronglySemismoothAt_socSpectralMap_iff.mp (h (WithLp.toLp 2 (a, 0)))).1

end Optimlib
