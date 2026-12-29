/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.LocalHessian
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Self-concordant Hessian comparison and gradient error

The mixed third-derivative bound controls the change of local length in every direction.
All estimates use a segment in the domain; Dikin containment is a separate condition.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

private theorem increasing_on_unit {g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasDerivAt g a t ∧ 0 ≤ a) :
    MonotoneOn g (Icc 0 1) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
  · intro t ht
    obtain ⟨_, ha, _⟩ := h t ht
    exact ha.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨_, ha, _⟩ := h t (interior_subset ht)
    exact ha.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨_, ha, hb⟩ := h t (interior_subset ht)
    rwa [ha.deriv]

private theorem unit_le {g : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasDerivAt g a t ∧ 0 ≤ a) : g 0 ≤ g 1 :=
  increasing_on_unit h (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one

private theorem step_pos {r t : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < 1 - t * r :=
  sub_pos.mpr ((mul_le_of_le_one_left hr₀ ht.2).trans_lt hr)

private theorem step_deriv (r t : ℝ) : HasDerivAt (fun s => 1 - s * r) (-r) t := by
  simpa using (((hasDerivAt_id' t).mul_const r).const_sub 1)

/-- Apply the diagonal estimate first: the reciprocal length decreases at speed at most one. -/
private theorem reciprocal_bound {g : ℝ → ℝ} (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < g t)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasDerivAt g a t ∧ |a| ≤ g t * g t) :
    ∀ t ∈ Icc (0 : ℝ) 1, g t * (1 - t * g 0) ≤ g 0 := by
  have hm : MonotoneOn (fun t => (g t)⁻¹ + t) (Icc 0 1) := by
    apply increasing_on_unit
    intro t ht
    obtain ⟨a, ha, hb⟩ := hg t ht
    have hpt := hp t ht
    refine ⟨_, (ha.inv hpt.ne').fun_add (hasDerivAt_id' t), ?_⟩
    rw [div_add_one (by positivity)]
    exact div_nonneg (by linarith [(le_abs_self a).trans hb]) (sq_nonneg _)
  intro t ht
  have h0 := hp 0 (left_mem_Icc.mpr zero_le_one)
  have h1 := hp t ht
  have h := hm (left_mem_Icc.mpr zero_le_one) ht ht.1
  dsimp at h
  field_simp at h
  linarith only [h]

private theorem compare_lengths {g : ℝ → ℝ} {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasDerivAt g a t ∧ |a| * (1 - t * r) ≤ r * g t) :
    (1 - r) * g 0 ≤ g 1 ∧ g 1 ≤ g 0 / (1 - r) := by
  constructor
  · have h : (fun t => g t / (1 - t * r)) 0 ≤ (fun t => g t / (1 - t * r)) 1 := by
      apply unit_le (g := fun t => g t / (1 - t * r))
      intro t ht
      obtain ⟨a, ha, hb⟩ := hg t ht
      have hs := step_pos hr₀ hr ht
      refine ⟨_, ha.div (step_deriv r t) hs.ne', div_nonneg ?_ (sq_nonneg _)⟩
      linarith only [hb, mul_le_mul_of_nonneg_right (neg_le_abs a) hs.le]
    simpa [le_div_iff₀ (sub_pos.mpr hr), mul_comm] using h
  · have h : (fun t => -(g t * (1 - t * r))) 0 ≤ (fun t => -(g t * (1 - t * r))) 1 := by
      apply unit_le (g := fun t => -(g t * (1 - t * r)))
      intro t ht
      obtain ⟨a, ha, hb⟩ := hg t ht
      refine ⟨_, (ha.mul (step_deriv r t)).fun_neg, ?_⟩
      linarith only [hb, mul_le_mul_of_nonneg_right (le_abs_self a) (step_pos hr₀ hr ht).le]
    simpa [le_div_iff₀ (sub_pos.mpr hr)] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D : Set E} {H : E → E →L[ℝ] E} {x d : E}

private theorem norm_deriv (hm : MixedSelfConcordantOn D H) (hp : HessianPosOn D H)
    {t : ℝ} (ht : x + t • d ∈ D) (u : E) :
    ∃ a, HasDerivAt (fun s : ℝ => localNorm (H (x + s • d)) u) a t ∧
      |a| ≤ localNorm (H (x + t • d)) d * localNorm (H (x + t • d)) u := by
  by_cases hu : u = 0
  · exact ⟨0, by simpa [hu] using hasDerivAt_const t (0 : ℝ), by simp [hu]⟩
  obtain ⟨a, ha, hb⟩ := hm _ ht d u
  have h : HasDerivAt (fun s : ℝ => ⟪H (x + s • d) u, u⟫) a t := by
    simpa only [Function.comp_def, add_assoc x, ← add_smul, add_comm t, sub_add_cancel,
      mul_one] using ha.comp_of_eq t ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  refine ⟨_, h.sqrt (hp _ ht u hu).ne', ?_⟩
  change |a / (2 * localNorm (H (x + t • d)) u)| ≤ _
  have hpos := hp.localNorm_pos ht hu
  rw [abs_div, abs_of_pos (show 0 < 2 * localNorm (H (x + t • d)) u by positivity),
    div_le_iff₀ (by positivity)]
  exact hb.trans_eq (by ring)

variable [FiniteDimensional ℝ E] {f : E → ℝ}

/-- Hessian comparison on an in-domain step. Convexity supplies the entire segment. -/
theorem HasLocalHessian.compare (hf : HasLocalHessian D f H) (hm : MixedSelfConcordantOn D H)
    (hp : HessianPosOn D H) (hx : x ∈ D) (hy : x + d ∈ D) (hr : localNorm (H x) d < 1) (u : E) :
    (1 - localNorm (H x) d) * localNorm (H x) u ≤ localNorm (H (x+d)) u ∧
    localNorm (H (x+d)) u ≤ localNorm (H x) u / (1 - localNorm (H x) d) := by
  by_cases hd : d = 0
  · simp [hd]
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : x + t • d ∈ D := by
    simpa using hf.convex.add_smul_sub_mem hx hy ht
  have hrec := reciprocal_bound (g := fun t : ℝ => localNorm (H (x + t • d)) d)
    (fun t ht => hp.localNorm_pos (hseg t ht) hd) (fun t ht => norm_deriv hm hp (hseg t ht) d)
  simp only [zero_smul, add_zero] at hrec
  suffices h : ∀ t ∈ Icc (0 : ℝ) 1,
      ∃ a, HasDerivAt (fun s : ℝ => localNorm (H (x + s • d)) u) a t ∧
        |a| * (1 - t * localNorm (H x) d) ≤ localNorm (H x) d * localNorm (H (x + t • d)) u by
    simpa using compare_lengths (g := fun t : ℝ => localNorm (H (x + t • d)) u)
      (localNorm_nonneg _ _) hr h
  intro t ht
  obtain ⟨a, ha, hb⟩ := norm_deriv hm hp (hseg t ht) u
  have hs := step_pos (localNorm_nonneg _ _) hr ht
  refine ⟨a, ha, (mul_le_mul_of_nonneg_right hb hs.le).trans ?_⟩
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (hrec t ht) (localNorm_nonneg _ _)

/-- Polarize a relative quadratic-form bound. The two test vectors balance the lengths of
`d` and `u`; this avoids any loss in the constant. -/
private theorem polar_bound (hf : HasLocalHessian D f H) (hp : HessianPosOn D H)
    (hx : x ∈ D) {y : E} (hy : y ∈ D) {c : ℝ}
    (h : ∀ v, |⟪H y v, v⟫ - ⟪H x v, v⟫| ≤ c * ⟪H x v, v⟫) (d u : E) :
    |⟪H y d, u⟫ - ⟪H x d, u⟫| ≤ c * localNorm (H x) d * localNorm (H x) u := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases hu : u = 0
  · simp [hu]
  let r := localNorm (H x) d
  let s := localNorm (H x) u
  have hr : 0 < r := hp.localNorm_pos hx hd
  have hs : 0 < s := hp.localNorm_pos hx hu
  have hexp (z : E) (hz : z ∈ D) (a : ℝ) :
      ⟪H z (s • d + a • u), s • d + a • u⟫ =
        s ^ 2 * ⟪H z d, d⟫ + 2 * s * a * ⟪H z d, u⟫ + a ^ 2 * ⟪H z u, u⟫ := by
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hf.symm z hz u d, real_inner_comm (H z d)]
    ring
  have hh (a : ℝ) := h (s • d + a • u)
  simp only [hexp x hx, hexp y hy, ← hf.localNorm_sq hx d, ← hf.localNorm_sq hx u,
    abs_le] at hh
  change |_ - _| ≤ c * r * s
  apply le_of_mul_le_mul_left _ (show 0 < 4 * r * s by positivity)
  rw [← abs_of_pos (show 0 < 4 * r * s by positivity), ← abs_mul, abs_le,
    abs_of_pos (show 0 < 4 * r * s by positivity)]
  have h₁ := hh r
  have h₂ := hh (-r)
  dsimp [r, s] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem hessian_error (hf : HasLocalHessian D f H) (hm : MixedSelfConcordantOn D H)
    (hp : HessianPosOn D H) (hx : x ∈ D) (hy : x + d ∈ D) (hr : localNorm (H x) d < 1)
    (u v : E) : |⟪H (x+d) u, v⟫ - ⟪H x u, v⟫| ≤
      (1 / (1 - localNorm (H x) d) ^ 2 - 1) * localNorm (H x) u * localNorm (H x) v := by
  let z := 1 - localNorm (H x) d
  have hz : 0 < z := sub_pos.mpr hr
  apply polar_bound hf hp hx hy (c := 1 / z ^ 2 - 1) _ u v
  intro w
  obtain ⟨hl, hu⟩ := hf.compare hm hp hx hy hr w
  have hl' : z ^ 2 * ⟪H x w, w⟫ ≤ ⟪H (x+d) w, w⟫ := by
    rw [← hf.localNorm_sq hx, ← hf.localNorm_sq hy, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hz.le (localNorm_nonneg _ _)) hl _
  have hu' : ⟪H (x+d) w, w⟫ ≤ ⟪H x w, w⟫ / z ^ 2 := by
    rw [← hf.localNorm_sq hx, ← hf.localNorm_sq hy, ← div_pow]
    exact pow_le_pow_left₀ (localNorm_nonneg _ _) hu _
  have hz' : 2 - 1 / z ^ 2 ≤ z ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (z ^ 2 - 1)]
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hz' (hf.nonneg x hx w), hl']
  · rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    exact sub_le_sub hu' le_rfl

private theorem remainder_le {g : ℝ → ℝ} {r s : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, ∃ a, HasDerivAt g a t ∧
      |a| ≤ (1 / (1 - t * r) ^ 2 - 1) * r * s) :
    |g 1 - g 0| ≤ r ^ 2 / (1 - r) * s := by
  -- Integrate the derivative bound by comparing with its explicit primitive.
  let b (t : ℝ) := (t * r) ^ 2 / (1 - t * r) * s
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt b ((1 / (1 - t * r) ^ 2 - 1) * r * s) t := by
    have hs := step_pos hr₀ hr ht
    refine (((((hasDerivAt_id' t).mul_const r).fun_pow 2).div (step_deriv r t)
      hs.ne').mul_const s).congr_deriv ?_
    field_simp
    ring
  have h₁ : b 0 + g 0 ≤ b 1 + g 1 := by
    apply unit_le (g := fun t => b t + g t)
    intro t ht
    obtain ⟨a, ha, h⟩ := hg t ht
    exact ⟨_, (hb t ht).fun_add ha, by linarith only [(neg_le_abs a).trans h]⟩
  have h₂ : b 0 - g 0 ≤ b 1 - g 1 := by
    apply unit_le (g := fun t => b t - g t)
    intro t ht
    obtain ⟨a, ha, h⟩ := hg t ht
    exact ⟨_, (hb t ht).fun_sub ha, sub_nonneg.mpr ((le_abs_self a).trans h)⟩
  simp [b] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂]

/-- Gradient Taylor remainder in the dual of the initial local norm. -/
theorem HasLocalHessian.taylor (hf : HasLocalHessian D f H) (hm : MixedSelfConcordantOn D H)
    (hp : HessianPosOn D H) (hx : x ∈ D) (hy : x + d ∈ D) (hr : localNorm (H x) d < 1) (u : E) :
    |⟪gradient f (x+d) - gradient f x - H x d, u⟫| ≤
      localNorm (H x) d ^ 2 / (1 - localNorm (H x) d) * localNorm (H x) u := by
  let g (t : ℝ) := ⟪gradient f (x + t • d) - t • H x d, u⟫
  have he : ⟪gradient f (x+d) - gradient f x - H x d, u⟫ = g 1 - g 0 := by
    simp [g, inner_sub_left]
    ring
  rw [he]
  apply remainder_le (localNorm_nonneg _ _) hr
  intro t ht
  have ht' : x + t • d ∈ D := by simpa using hf.convex.add_smul_sub_mem hx hy ht
  have htd : localNorm (H x) (t • d) = t * localNorm (H x) d := by
    rw [localNorm_smul, abs_of_nonneg ht.1]
  have htr : localNorm (H x) (t • d) < 1 := by
    rw [htd]
    exact (mul_le_of_le_one_left (localNorm_nonneg _ _) ht.2).trans_lt hr
  have h := hessian_error hf hm hp hx ht' htr d u
  rw [htd] at h
  refine ⟨_, ?_, h⟩
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using ((hasDerivAt_id' t).smul_const d).const_add x
  have hg := ((hf.hasFDerivAt _ ht').comp_hasDerivAt t hl).fun_sub
    ((hasDerivAt_id' t).smul_const (H x d))
  simpa only [g, Function.comp_def, one_smul, inner_zero_right, zero_add, inner_sub_left] using
    hg.inner ℝ (hasDerivAt_const t u)

section Quadratic

omit [FiniteDimensional ℝ E] in
/-- Constant Hessians satisfy the mixed bound with zero third derivative. -/
theorem mixedSelfConcordantOn_const (D : Set E) (A : E →L[ℝ] E) :
    MixedSelfConcordantOn D (fun _ => A) := by
  intro x hx d u
  refine ⟨0, hasDerivAt_const _ _, ?_⟩
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) (localNorm_nonneg _ _)) (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
theorem hessianPosOn_id (D : Set E) : HessianPosOn D (fun _ => ContinuousLinearMap.id ℝ E) :=
  fun _ _ _ hu => real_inner_self_pos.mpr hu

omit [FiniteDimensional ℝ E] in
theorem localNorm_id (x : E) : localNorm (ContinuousLinearMap.id ℝ E) x = ‖x‖ := by
  rw [localNorm, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg x)]

theorem gradient_halfNormSq (x : E) : gradient (fun z => ‖z‖ ^ 2 / 2) x = x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  simp only [div_eq_mul_inv]
  refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.mul_const _).congr_fderiv ?_
  ext v
  simp [two_smul]
  ring

theorem hasLocalHessian_normSq : HasLocalHessian (univ : Set E) (fun x => ‖x‖ ^ 2 / 2)
    (fun _ => ContinuousLinearMap.id ℝ E) := by
  refine ⟨isOpen_univ, convex_univ, ((contDiff_norm_sq ℝ).div_const 2).contDiffOn, ?_,
    fun _ _ _ _ => rfl, fun _ _ _ => real_inner_self_nonneg⟩
  intro x hx
  rw [show gradient (fun z : E => ‖z‖ ^ 2 / 2) = id from funext gradient_halfNormSq]
  exact hasFDerivAt_id x

end Quadratic

section NegLog

/-- Hessian of the negative logarithm on the positive ray. -/
noncomputable def negLogHessian (x : ℝ) : ℝ →L[ℝ] ℝ :=
  (x ^ 2)⁻¹ • ContinuousLinearMap.id ℝ ℝ

private theorem negLog_form (x u : ℝ) : ⟪negLogHessian x u, u⟫ = u ^ 2 / x ^ 2 := by
  simp [negLogHessian, div_eq_mul_inv]
  ring

theorem localNorm_negLogHessian {x : ℝ} (hx : 0 < x) (u : ℝ) :
    localNorm (negLogHessian x) u = |u| / x := by
  rw [localNorm, negLog_form, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Real.sqrt_sq hx.le]

theorem gradient_negLog {x : ℝ} (hx : 0 < x) :
    gradient (fun z => -Real.log z) x = -x⁻¹ :=
  (Real.hasDerivAt_log hx.ne').fun_neg.hasGradientAt'.gradient

theorem hasLocalHessian_negLog : HasLocalHessian (Ioi 0) (fun x => -Real.log x) negLogHessian := by
  refine ⟨isOpen_Ioi, convex_Ioi 0, ?_, ?_, ?_, ?_⟩
  · exact (contDiffOn_id.log (fun _ h => (mem_Ioi.mp h).ne')).neg
  · intro x hx
    have hd := ((hasDerivAt_id' x).inv (mem_Ioi.mp hx).ne').fun_neg.hasFDerivAt
    refine (hd.congr_fderiv ?_).congr_of_eventuallyEq ?_
    · ext
      simp [negLogHessian, div_eq_mul_inv, mul_comm]
    · filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using gradient_negLog hy
  · intro x hx u v
    simp [negLogHessian]
    ring
  · intro x hx u
    rw [negLog_form]
    positivity

theorem hessianPosOn_negLog : HessianPosOn (Ioi 0) negLogHessian := by
  intro x hx u hu
  rw [negLog_form]
  exact div_pos (sq_pos_of_ne_zero hu) (sq_pos_of_ne_zero (mem_Ioi.mp hx).ne')

/-- The sharp mixed estimate for the log barrier on a ray. -/
theorem mixedSelfConcordantOn_negLog : MixedSelfConcordantOn (Ioi 0) negLogHessian := by
  intro x hx d u
  have hx' : 0 < x := hx
  have hd : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x
  refine ⟨-2 * d * u ^ 2 / x ^ 3, ?_, ?_⟩
  · simp only [negLog_form]
    refine ((hasDerivAt_const 0 (u ^ 2)).div (hd.fun_pow 2) (by simp [hx'.ne'])).congr_deriv ?_
    simp
    field_simp
  · rw [localNorm_negLogHessian hx', localNorm_negLogHessian hx', abs_div, abs_mul, abs_mul,
      abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg u),
      abs_of_pos (by positivity : 0 < x ^ 3), div_pow, sq_abs]
    exact le_of_eq (by ring)

theorem dikinOn_negLog : DikinOn (Ioi 0) negLogHessian := by
  intro x hx d hd
  rw [localNorm_negLogHessian hx, div_lt_one hx] at hd
  exact mem_Ioi.mpr (by linarith only [(neg_le_abs d).trans_lt hd])

end NegLog

end Optimlib
