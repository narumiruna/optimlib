/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.ConicBarrier
public import Optimlib.Algorithm.InteriorPoint.LinearProgram
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-!
# The orthant logarithmic barrier

In the coordinates `d i / x i` the local norm is Euclidean. Each such coordinate
controls positivity after a step and contributes to the mixed derivative bound.
The LP central equations use `μ = 1 / t`, where `t` is the objective weight.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {ι : Type*} [Fintype ι]

local notation "X" => EuclideanSpace ℝ ι
local notation "D" => interior (nonnegOrthant ι : Set X)

theorem mem_interior_nonnegOrthant (x : X) : x ∈ D ↔ ∀ i, 0 < x i := by
  have h : (nonnegOrthant ι : Set X) = ⋂ i, (fun y : X => y i) ⁻¹' Set.Ici 0 := by
    ext y
    rw [Set.mem_iInter]
    exact mem_nonnegOrthant y
  rw [h, interior_iInter_of_finite, Set.mem_iInter]
  apply forall_congr'
  intro i
  rw [← (PiLp.isOpenMap_apply 2 _ i).preimage_interior_eq_interior_preimage
    (PiLp.continuous_apply 2 _ i), interior_Ici]
  rfl

/-- Diagonal operator with entries `1 / xᵢ²`. -/
def lpBarrierHessian (x : X) : X →L[ℝ] X :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (x i ^ 2)⁻¹ • PiLp.proj 2 (fun _ : ι => ℝ) i)

omit [Fintype ι] in
theorem lpBarrierHessian_apply (x d : X) (i : ι) :
    lpBarrierHessian x d i = d i / (x i) ^ 2 := by
  change (x i ^ 2)⁻¹ * d i = _
  rw [div_eq_mul_inv, mul_comm]

theorem gradient_lpLogBarrier_apply {x : X} (hx : ∀ i, 0 < x i) (i : ι) :
    gradient lpLogBarrier x i = -(x i)⁻¹ := by
  let g : X := WithLp.toLp 2 fun j => -(x j)⁻¹
  have hg : HasGradientAt lpLogBarrier g x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine (HasFDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x j).log (hx j).ne')).fun_neg.congr_fderiv ?_
    ext d
    simp [sum_apply, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, g, mul_comm]
  rw [hg.gradient]

private theorem lpBarrier_deriv {x : X} (hx : x ∈ D) :
    HasFDerivAt (gradient lpLogBarrier) (lpBarrierHessian x) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  have hi := (mem_interior_nonnegOrthant x).mp hx i
  have hd := ((hasDerivAt_inv hi.ne').comp_hasFDerivAt x
    (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x i)).fun_neg
  refine (hd.congr_fderiv ?_).congr_of_eventuallyEq ?_
  · ext d
    simp [lpBarrierHessian_apply, div_eq_mul_inv, mul_comm]
  · filter_upwards [isOpen_interior.mem_nhds hx] with y hy using
      gradient_lpLogBarrier_apply ((mem_interior_nonnegOrthant y).mp hy) i

private theorem lpBarrier_quadratic (x d : X) :
    ⟪lpBarrierHessian x d, d⟫ = ∑ i, (d i / x i) ^ 2 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.inner_apply, lpBarrierHessian_apply, div_pow]
  ring

theorem localNorm_lpBarrierHessian_sq (x d : X) :
    localNorm (lpBarrierHessian x) d ^ 2 = ∑ i, (d i / x i) ^ 2 := by
  rw [localNorm, lpBarrier_quadratic, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

private theorem lpBarrier_coordinate_le (x d : X) (i : ι) :
    |d i / x i| ≤ localNorm (lpBarrierHessian x) d := by
  apply le_of_sq_le_sq _ (localNorm_nonneg _ _)
  rw [sq_abs, localNorm_lpBarrierHessian_sq]
  exact Finset.single_le_sum (f := fun j => (d j / x j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem lpBarrier_local : HasLocalHessian D lpLogBarrier lpBarrierHessian := by
  refine ⟨isOpen_interior, (nonnegOrthant ι).convex.interior, ?_, fun _ => lpBarrier_deriv,
    ?_, ?_⟩
  · unfold lpLogBarrier
    refine ContDiffOn.neg (ContDiffOn.sum fun i _ => ?_)
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : ι => ℝ) i).contDiff.contDiffOn.log
      fun x hx => ((mem_interior_nonnegOrthant x).mp hx i).ne'
  · intro x _ u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.inner_apply, Real.inner_apply, lpBarrierHessian_apply, lpBarrierHessian_apply]
    ring
  · intro x _ u
    rw [lpBarrier_quadratic]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem lpBarrier_mixed : MixedSelfConcordantOn D lpBarrierHessian := by
  intro x hx d u
  have hd (i : ι) : HasDerivAt (fun t : ℝ => (u i / (x i + t * d i)) ^ 2)
      (-2 * (d i / x i) * (u i / x i) ^ 2) 0 := by
    have hi := (mem_interior_nonnegOrthant x).mp hx i
    have hl := ((hasDerivAt_id' (0 : ℝ)).mul_const (d i)).const_add (x i)
    refine (((hasDerivAt_const (0 : ℝ) (u i)).fun_div hl
      (by simpa using hi.ne')).fun_pow 2).congr_deriv ?_
    norm_num
    ring
  refine ⟨∑ i, -2 * (d i / x i) * (u i / x i) ^ 2, ?_, ?_⟩
  · simp_rw [lpBarrier_quadratic]
    exact HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  · rw [localNorm_lpBarrierHessian_sq, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg (u i / x i))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lpBarrier_coordinate_le x d i)
      (by norm_num)) (sq_nonneg _)

private theorem lpBarrier_pairing {x : X} (hx : ∀ i, 0 < x i) (z : X) :
    -⟪gradient lpLogBarrier x, z⟫ = ∑ i, z i / x i := by
  rw [PiLp.inner_apply]
  simp [gradient_lpLogBarrier_apply hx, div_eq_mul_inv]

/-- The sum of negative logarithms has barrier parameter equal to the dimension. -/
theorem orthantBarrier (ι : Type*) [Fintype ι] [Nonempty ι] :
    ConicBarrier (nonnegOrthant ι) lpLogBarrier lpBarrierHessian (Fintype.card ι) := by
  refine ⟨?_, lpBarrier_local, ?_, lpBarrier_mixed, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast Fintype.card_pos (α := ι)
  · intro x hx d hd
    rw [lpBarrier_quadratic]
    obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, d i = 0 from fun h => hd (PiLp.ext h))
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i,
      sq_pos_of_ne_zero (div_ne_zero hi ((mem_interior_nonnegOrthant x).mp hx i).ne')⟩
  · intro x hx d hd
    refine (mem_interior_nonnegOrthant _).mpr fun i => ?_
    have hi := (mem_interior_nonnegOrthant x).mp hx i
    have h := (abs_lt.mp ((lpBarrier_coordinate_le x d i).trans_lt hd)).1
    rw [lt_div_iff₀ hi, neg_one_mul] at h
    rw [PiLp.add_apply, add_comm]
    exact neg_lt_iff_pos_add.mp h
  · intro x hx
    refine PiLp.ext fun i => ?_
    have hi := (mem_interior_nonnegOrthant x).mp hx
    rw [PiLp.neg_apply, gradient_lpLogBarrier_apply hi, neg_neg, lpBarrierHessian_apply]
    field_simp [(hi i).ne']
  · intro x hx
    have hi := (mem_interior_nonnegOrthant x).mp hx
    rw [lpBarrier_pairing hi]
    simp [fun i => div_self (hi i).ne']
  · intro x hx z hz
    have hi := (mem_interior_nonnegOrthant x).mp hx
    have hn (i : ι) (_ : i ∈ Finset.univ) : 0 ≤ z i / x i :=
      div_nonneg ((mem_nonnegOrthant z).mp hz i) (hi i).le
    rw [lpBarrier_pairing hi]
    apply le_of_sq_le_sq _ (Finset.sum_nonneg hn)
    rw [localNorm_lpBarrierHessian_sq]
    exact Finset.sum_sq_le_sq_sum_of_nonneg hn

variable [Nonempty ι] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [FiniteDimensional ℝ Y]

/-- At zero decrement the path certificate satisfies the coordinatewise LP central
equations, so `LPCentral.gap_eq` gives the same gap `card ι / t`. -/
theorem lpCentral_of_pathDecrement_eq_zero {A : X →L[ℝ] Y} {b : Y} {c x : X} {t : ℝ}
    (hA : Function.Surjective A) (hx : x ∈ D) (hb : A x = b) (ht : 0 < t)
    (hl : pathDecrement A c lpLogBarrier lpBarrierHessian t x = 0) :
    let y := pathDual A c lpLogBarrier lpBarrierHessian t x
    LPCentral A b c (1 / t) ⟨x, y, c - A.adjoint y⟩ := by
  intro y
  have hi := (mem_interior_nonnegOrthant x).mp hx
  have hd := ((orthantBarrier ι).exact_center hA hx hb ht hl).1
  have hs := (orthantBarrier ι).slack hA hx ht c
  rw [hd, map_zero, add_zero] at hs
  have hprod (i : ι) : x i * (c - A.adjoint y) i = 1 / t := by
    have h : t * (c - A.adjoint y) i = -(gradient lpLogBarrier x i) :=
      congrArg (fun v : X => v i) hs
    rw [gradient_lpLogBarrier_apply hi, neg_neg] at h
    rw [eq_div_iff ht.ne', mul_assoc, mul_comm _ t, h, mul_inv_cancel₀ (hi i).ne']
  have hp := one_div_pos.mpr ht
  exact ⟨⟨hb, rfl, hi, fun i => pos_of_mul_pos_right (hp.trans_eq (hprod i).symm) (hi i).le⟩,
    Fintype.card_pos, hp, hprod⟩

end

end Optimlib
