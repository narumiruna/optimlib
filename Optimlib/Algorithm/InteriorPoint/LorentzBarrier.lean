/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.ConicBarrier
public import Optimlib.Algorithm.InteriorPoint.SecondOrder

/-!
# The Lorentz cone barrier has parameter two

Work directly with the Lorentz form, divided by the determinant at the base point.
This avoids a choice of spatial axis, even on the scalar ray. The mixed derivative
is a Hessian pairing with a vector whose local length can be computed exactly.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
variable {x : WithLp 2 (ℝ × E)}

private theorem reflect_symm (u v : V) : ⟪socReflect u, v⟫ = ⟪socReflect v, u⟫ := by
  rw [socReflect_inner, socReflect_inner, real_inner_comm u.snd, mul_comm]

private theorem det_eq (u : V) : socDet u = ⟪socReflect u, u⟫ := by
  rw [socReflect_inner, real_inner_self_eq_norm_sq, ← sq, socDet]

/-- The Lorentz form normalized to take value one on the base point. -/
private def B (x u v : V) := ⟪socReflect u, v⟫ / socDet x

private theorem B_symm (x u v : V) : B x u v = B x v u := by
  unfold B
  rw [reflect_symm u]

private theorem B_self (hx : x ∈ interior K) : B x x x = 1 := by
  rw [B, ← det_eq, div_self (socDet_pos hx).ne']

private theorem B_cone (hx : x ∈ interior K) {z : V} (hz : z ∈ secondOrderCone E) :
    0 ≤ B x x z ∧ 0 ≤ B x z z := by
  have hr : socReflect x ∈ secondOrderCone E := by
    simpa [socReflect] using (mem_interior_secondOrderCone _).mp hx |>.le
  have h := (mem_secondOrderCone_iff_inner_nonneg E _).mp hr z hz
  refine ⟨div_nonneg h (socDet_pos hx).le, div_nonneg ?_ (socDet_pos hx).le⟩
  rw [← det_eq, socDet, sub_nonneg]
  exact pow_le_pow_left₀ (norm_nonneg _) ((mem_secondOrderCone _).mp hz) 2

/-- The Lorentz form is negative definite on the Lorentz-orthogonal complement of `x`. -/
private theorem B_orthogonal (hx : x ∈ interior K) {r : V} (hr : B x x r = 0)
    (hn : 0 ≤ B x r r) : r = 0 := by
  have hx' := (mem_interior_secondOrderCone _).mp hx
  have he := (div_eq_zero_iff.mp hr).resolve_right (socDet_pos hx).ne'
  rw [socReflect_inner, sub_eq_zero] at he
  have hq := (le_div_iff₀ (socDet_pos hx)).mp hn
  rw [zero_mul, ← det_eq, socDet, sub_nonneg, ← sq_abs r.fst] at hq
  have hs := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hq
  have h0 : |r.fst| = 0 := by
    by_contra h0
    have hlt := mul_lt_mul_of_pos_right hx' (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0))
    have hle := (abs_real_inner_le_norm x.snd r.snd).trans
      (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
    rw [← he, abs_mul, abs_of_pos ((norm_nonneg _).trans_lt hx')] at hle
    exact hlt.not_ge hle
  have hr₀ := abs_eq_zero.mp h0
  have hr₁ := norm_le_zero_iff.mp (hs.trans_eq h0)
  rw [WithLp.ext_iff, Prod.ext_iff]
  exact ⟨hr₀, hr₁⟩

variable [FiniteDimensional ℝ E]

/-- The Lorentz reflection as a continuous linear map for Fréchet derivatives. -/
def socReflectL : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := socReflect
    map_add' := by intros; simp [socReflect, WithLp.ext_iff, add_comm]
    map_smul' := by intros; simp [socReflect, WithLp.ext_iff] }

@[simp] theorem socReflectL_apply (u : V) : socReflectL u = socReflect u := rfl

/-- The Hessian is a multiple of the Lorentz reflection plus a rank-one correction. -/
def socLogBarrierHessian (x : V) : V →L[ℝ] V :=
  (-(2 / socDet x)) • socReflectL +
    ((4 / socDet x ^ 2) • innerSL ℝ (socReflect x)).smulRight (socReflect x)

theorem socLogBarrierHessian_apply (x u : V) :
    socLogBarrierHessian x u = (-(2 / socDet x)) • socReflect u +
      (4 * ⟪socReflect x, u⟫ / socDet x ^ 2) • socReflect x := by
  rw [mul_div_right_comm]
  rfl

/-- At the unit point all directions have the same Hessian scaling. -/
theorem socLogBarrierHessian_unit (u : V) :
    socLogBarrierHessian (socUnit E) u = (2 : ℝ) • u := by
  rw [socLogBarrierHessian_apply, socReflect_inner]
  simp [WithLp.ext_iff, Prod.ext_iff, socUnit, socDet, socReflect]
  ring

private theorem det_deriv (x : V) :
    HasFDerivAt socDet ((2 : ℝ) • innerSL ℝ (socReflect x)) x := by
  have h : (socDet : V → ℝ) = fun u => ⟪socReflectL u, u⟫ := funext det_eq
  rw [h]
  apply ((socReflectL.hasFDerivAt (x := x)).inner ℝ (hasFDerivAt_id x)).congr_fderiv
  ext u
  change ⟪socReflect x, u⟫ + ⟪socReflect u, x⟫ = 2 * ⟪socReflect x, u⟫
  rw [reflect_symm u, two_mul]

/-- Identify the gradient used by the Newton system with the central slack formula. -/
theorem gradient_socLogBarrier (hx : x ∈ interior K) :
    gradient socLogBarrier x = socLogBarrierGradient x := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  apply ((det_deriv x).log (socDet_pos hx).ne').neg.congr_fderiv
  ext u
  simp [socLogBarrierGradient]
  ring

private theorem gradient_deriv (hx : x ∈ interior K) :
    HasFDerivAt (gradient socLogBarrier) (socLogBarrierHessian x) x := by
  have hd := ((hasDerivAt_const (socDet x) (2 : ℝ)).div (hasDerivAt_id' (socDet x))
    (socDet_pos hx).ne').neg.comp_hasFDerivAt x (det_deriv x)
  apply HasFDerivAt.congr_of_eventuallyEq (f := socLogBarrierGradient)
  · apply (hd.fun_smul (socReflectL.hasFDerivAt (x := x))).congr_fderiv
    ext u
    change (-(2 / socDet x)) • socReflect u +
      (-((0 * socDet x - 2 * 1) / socDet x ^ 2) * (2 * ⟪socReflect x, u⟫)) • socReflect x = _
    rw [socLogBarrierHessian_apply]
    congr 2
    ring
  · filter_upwards [isOpen_interior.mem_nhds hx] with y hy using gradient_socLogBarrier hy

private theorem hessian_inner (x u v : V) :
    ⟪socLogBarrierHessian x u, v⟫ = 4 * B x x u * B x x v - 2 * B x u v := by
  rw [socLogBarrierHessian_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  unfold B
  ring

private theorem hessian_pos : HessianPosOn (interior K) socLogBarrierHessian := by
  intro x hx u hu
  rw [hessian_inner]
  by_contra! hle
  let r := u - B x x u • x
  have hsub (v : V) : B x v r = B x v u - B x x u * B x v x := by
    simp only [B, r, inner_sub_right, real_inner_smul_right]
    ring
  have hr : B x x r = 0 := by rw [hsub, B_self hx, mul_one, sub_self]
  have hq : B x r r = B x u u - B x x u ^ 2 := by
    rw [hsub, B_symm x r u, hsub, B_symm x r x, hr, B_symm x u x]
    ring
  have hr₀ := B_orthogonal hx hr (by nlinarith [sq_nonneg (B x x u)])
  have hz : B x r r = 0 := by rw [hr₀, B, inner_zero_right, zero_div]
  have ha : B x x u = 0 := by nlinarith
  apply hu
  simpa [r, ha] using hr₀

private theorem local_hessian :
    HasLocalHessian (interior K) socLogBarrier socLogBarrierHessian := by
  refine ⟨isOpen_interior, (secondOrderCone E).convex.interior, ?_,
    fun _ hx => gradient_deriv hx, ?_, ?_⟩
  · have h : ContDiff ℝ 3 (socDet : V → ℝ) := by
      rw [show (socDet : V → ℝ) = fun u => ⟪socReflectL u, u⟫ from funext det_eq]
      exact (socReflectL (E := E)).contDiff.inner ℝ contDiff_id
    exact (h.contDiffOn.log fun _ hx => (socDet_pos hx).ne').neg
  · intro x _ u v
    rw [real_inner_comm _ u, hessian_inner, hessian_inner, B_symm x v u]
    ring
  · intro x hx u
    by_cases hu : u = 0
    · simp [hu]
    exact (hessian_pos x hx u hu).le

/-- A step of local length less than one preserves determinant positivity. The pairing
with the base point then excludes the opposite sheet. -/
private theorem dikin : DikinOn (interior K) socLogBarrierHessian := by
  intro x hx d hd
  have h := (sq_lt_sq₀ (localNorm_nonneg _ _) zero_le_one).mpr hd
  rw [local_hessian.localNorm_sq hx, hessian_inner] at h
  have ha : B x x (x + d) = 1 + B x x d := by
    rw [← B_self hx, B, inner_add_right, add_div]
    rfl
  have hq : 0 < socDet (x + d) := by
    have he : B x (x + d) (x + d) = 1 + 2 * B x x d + B x d d := by
      have hadd (u : V) : B x u (x + d) = B x u x + B x u d := by
        simp only [B, inner_add_right, add_div]
      rw [hadd, B_symm x _ x, ha, B_symm x (x + d) d, hadd, B_symm x d x]
      ring
    have hp : 0 < B x (x + d) (x + d) := by
      rw [he]
      nlinarith only [h, sq_nonneg (2 * B x x d + 1)]
    rw [B, ← det_eq, div_pos_iff_of_pos_right (socDet_pos hx)] at hp
    exact hp
  have hcs := local_hessian.cauchy_schwarz hx x d
  rw [hessian_inner, B_self hx, localNorm, hessian_inner, B_self hx] at hcs
  have ha' : 0 < B x x (x + d) := by
    rw [ha]
    have hs : Real.sqrt (4 * 1 * 1 - 2 * 1) ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
    have hlt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hs hd (localNorm_nonneg _ _) zero_lt_two
    linarith only [(abs_lt.mp (hcs.trans_lt hlt)).1]
  rw [← socLogBarrierDomain_eq_interior]
  refine ⟨?_, hq⟩
  by_contra! ht
  have hz : -(x + d) ∈ secondOrderCone E := by
    rw [mem_secondOrderCone, WithLp.neg_fst, WithLp.neg_snd, norm_neg]
    apply (sq_le_sq₀ (norm_nonneg _) (neg_nonneg.mpr ht)).mp
    rw [neg_sq]
    exact (sub_pos.mp hq).le
  have hn := (B_cone hx hz).1
  rw [B, inner_neg_right, neg_div, neg_nonneg] at hn
  exact ha'.not_ge hn

private theorem mixed_deriv (hx : x ∈ interior K) (d u : V) :
    HasDerivAt (fun t : ℝ => ⟪socLogBarrierHessian (x + t • d) u, u⟫)
      (-4 * ⟪socLogBarrierHessian x d, B x x u • u - (B x u u / 2) • x⟫) 0 := by
  have hq := hasDerivAt_socDet x d
  have hn : socDet (x + (0 : ℝ) • d) ≠ 0 := by simpa using (socDet_pos hx).ne'
  have hlin : HasDerivAt (fun t : ℝ => ⟪socReflect (x + t • d), u⟫) ⟪socReflect d, u⟫ 0 := by
    simp_rw [fun v => reflect_symm v u]
    simpa using (hasDerivAt_const (0 : ℝ) (socReflect u)).inner ℝ
      (((hasDerivAt_id' (0 : ℝ)).smul_const d).const_add x)
  have ha : HasDerivAt (fun t : ℝ => B (x + t • d) (x + t • d) u)
      (B x d u - 2 * B x x u * B x x d) 0 := by
    apply (hlin.div hq hn).congr_deriv
    simp only [zero_smul, add_zero, B]
    field_simp [(socDet_pos hx).ne']
  have hb : HasDerivAt (fun t : ℝ => B (x + t • d) u u) (-2 * B x u u * B x x d) 0 := by
    apply ((hasDerivAt_const (0 : ℝ) ⟪socReflect u, u⟫).div hq hn).congr_deriv
    simp only [zero_smul, add_zero, B]
    ring
  simp_rw [fun y => hessian_inner y u u, mul_assoc (4 : ℝ)]
  apply (((ha.fun_mul ha).const_mul 4).fun_sub (hb.const_mul 2)).congr_deriv
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    hessian_inner, hessian_inner, B_self hx, B_symm x d x, zero_smul, add_zero]
  ring

/-- Write the mixed derivative as `-4` times a Hessian pairing with `v`. An exact
difference-of-squares identity bounds the length of `v` by half the squared length of `u`. -/
private theorem mixed : MixedSelfConcordantOn (interior K) socLogBarrierHessian := by
  intro x hx d u
  refine ⟨_, mixed_deriv hx d u, ?_⟩
  let v := B x x u • u - (B x u u / 2) • x
  have he : ⟪socLogBarrierHessian x v, v⟫ =
      ⟪socLogBarrierHessian x u, u⟫ ^ 2 / 4 - B x u u ^ 2 / 2 := by
    simp only [v, map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hessian_inner, B_self hx, B_symm x u x]
    ring
  have hv : localNorm (socLogBarrierHessian x) v ≤
      localNorm (socLogBarrierHessian x) u ^ 2 / 2 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [local_hessian.localNorm_sq hx, local_hessian.localNorm_sq hx, he]
    nlinarith only [sq_nonneg (B x u u)]
  rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h := (local_hessian.cauchy_schwarz hx d v).trans
    (mul_le_mul_of_nonneg_left hv (localNorm_nonneg _ _))
  exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

/-- The single Lorentz cone has a degree-two barrier, including when `E` is trivial. -/
theorem socLogBarrier_conicBarrier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ConicBarrier (secondOrderCone E) socLogBarrier socLogBarrierHessian 2 := by
  refine ⟨one_le_two, local_hessian, hessian_pos, mixed, dikin, ?_, ?_, ?_⟩
  · intro x hx
    rw [socLogBarrierHessian_apply, gradient_socLogBarrier hx, socLogBarrierGradient,
      ← det_eq, ← add_smul, ← neg_smul]
    congr 1
    field_simp [(socDet_pos hx).ne']
    ring
  · intro x hx
    rw [gradient_socLogBarrier hx, inner_socLogBarrierGradient_self hx, neg_neg]
  · intro x hx z hz
    obtain ⟨ha, hb⟩ := B_cone hx hz
    have he : -⟪gradient socLogBarrier x, z⟫ = 2 * B x x z := by
      rw [gradient_socLogBarrier hx, socLogBarrierGradient, real_inner_smul_left, B]
      ring
    rw [he, localNorm, Real.sqrt_le_iff, hessian_inner]
    exact ⟨mul_nonneg zero_le_two ha, by linarith only [hb]⟩

/-- With zero decrement, the Newton certificate satisfies the SOC central slack equation
at `μ = 1/t` and recovers the exact gap `2/t`. -/
theorem socLogBarrier_central_of_zero_decrement {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {A : V →L[ℝ] F} {b : F} {c : V} {t : ℝ}
    (hA : Function.Surjective A) (hx : x ∈ interior K) (hb : A x = b) (ht : 0 < t)
    (hl : pathDecrement A c socLogBarrier socLogBarrierHessian t x = 0) :
    let y := pathDual A c socLogBarrier socLogBarrierHessian t x
    c - A.adjoint y = (-(1 / t)) • socLogBarrierGradient x ∧
    y ∈ conicDualFeasible (secondOrderCone E) A c ∧ ⟪c, x⟫ - ⟪b, y⟫ = 2 / t := by
  intro y
  have h := socLogBarrier_conicBarrier E
  have hd := (h.exact_center hA hx hb ht hl).1
  have hs : c - A.adjoint y = (-(1 / t)) • socLogBarrierGradient x := by
    have hs := h.slack hA hx ht c
    rw [hd, map_zero, add_zero, gradient_socLogBarrier hx] at hs
    rw [one_div, neg_smul, ← smul_neg, ← hs, inv_smul_smul₀ ht.ne']
  refine ⟨hs, ?_⟩
  simpa only [← mul_div_assoc, mul_one] using
    socp_dualFeasible_gap_of_central (one_div_pos.mpr ht) hb hx hs

end

end Optimlib
