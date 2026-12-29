module

public import Optimlib.Algorithm.BlockCoordinate

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι K : Type*} [DecidableEq ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r : ℝ} (w : EuclideanSpace ℝ ι) (j : ι)

noncomputable def lassoCoordinateValue (r : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  let a := B (EuclideanSpace.single j 1)
  if ‖a‖ = 0 then 0 else softThreshold (r / ‖a‖ ^ 2) (w j - ⟪a, B w - b⟫ / ‖a‖ ^ 2)

noncomputable def lassoCoordinateStep (r : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) :
    EuclideanSpace ℝ ι :=
  blockReplace w j (lassoCoordinateValue B b r w j)

@[simp] theorem lassoCoordinateStep_apply_same :
    lassoCoordinateStep B b r w j j = lassoCoordinateValue B b r w j :=
  blockReplace_apply_same _ _ _

@[simp] theorem lassoCoordinateStep_apply_of_ne {i : ι} (h : i ≠ j) :
    lassoCoordinateStep B b r w j i = w i :=
  blockReplace_apply_of_ne _ _ h

theorem lassoCoordinateValue_of_eq_zero (h : B (EuclideanSpace.single j 1) = 0) :
    lassoCoordinateValue B b r w j = 0 := by
  simp [lassoCoordinateValue, h]

theorem lassoCoordinateValue_of_ne_zero (h : B (EuclideanSpace.single j 1) ≠ 0) :
    lassoCoordinateValue B b r w j =
      softThreshold (r / ‖B (EuclideanSpace.single j 1)‖ ^ 2)
        (w j - ⟪B (EuclideanSpace.single j 1), B w - b⟫ / ‖B (EuclideanSpace.single j 1)‖ ^ 2) := by
  simp [lassoCoordinateValue, h]

theorem lasso_residual_blockReplace (z : ℝ) :
    B (blockReplace w j z) - b = B w - b + (z - w j) • B (EuclideanSpace.single j 1) := by
  have he : PiLp.single 2 j (z - w j) = (z - w j) • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    by_cases hi : i = j <;> simp [EuclideanSpace.single, hi]
  rw [blockReplace, he, map_add, map_smul, add_sub_right_comm]

theorem lassoCoordinateStep_residual :
    B (lassoCoordinateStep B b r w j) - b =
      B w - b + (lassoCoordinateStep B b r w j j - w j) • B (EuclideanSpace.single j 1) := by
  rw [lassoCoordinateStep, blockReplace_apply_same, lasso_residual_blockReplace]

variable [Fintype ι]

private theorem lassoObjective_blockReplace_sub (z : ℝ) :
    lassoObjective B b r (blockReplace w j z) - lassoObjective B b r w =
      (z - w j) * ⟪B (EuclideanSpace.single j 1), B w - b⟫ +
        ‖B (EuclideanSpace.single j 1)‖ ^ 2 * (z - w j) ^ 2 / 2 + r * (|z| - |w j|) := by
  have hl : VectorNorm.l1 ι (blockReplace w j z) - VectorNorm.l1 ι w = |z| - |w j| :=
    sum_blockReplace_sub (fun _ x => |x|) w j z
  rw [lassoObjective, lassoObjective, lasso_residual_blockReplace, norm_add_sq_real,
    real_inner_smul_right, real_inner_comm, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← hl]
  ring

theorem isMinOn_lassoCoordinate_iff (hr : 0 < r) (z : ℝ) :
    IsMinOn (fun u => lassoObjective B b r (blockReplace w j u)) univ z ↔
      z = lassoCoordinateValue B b r w j := by
  rw [isMinOn_univ_iff]
  refine Iff.trans (forall_congr' fun u => (sub_le_sub_iff_right
    (lassoObjective B b r w)).symm) ?_
  simp only [lassoObjective_blockReplace_sub]
  by_cases h : B (EuclideanSpace.single j 1) = 0
  · rw [lassoCoordinateValue_of_eq_zero B b w j h]
    simp only [h, inner_zero_left, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0),
      zero_mul, zero_div, zero_add, mul_le_mul_iff_right₀ hr, sub_le_sub_iff_right]
    exact ⟨fun hz => abs_nonpos_iff.mp ((hz 0).trans_eq abs_zero),
      fun hz u => by rw [hz, abs_zero]; exact abs_nonneg u⟩
  have ht := inv_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  rw [lassoCoordinateValue_of_ne_zero B b w j h, div_eq_inv_mul r,
    ← blockSoftThreshold_real (mul_pos ht hr).le, ← prox_mul_norm hr ht, eq_comm]
  simp only [Real.norm_eq_abs]
  rw [prox_eq_iff_isMinOn (isProperFunction_mul_abs r) (convex_realEpigraph_mul_abs hr.le)
      (lowerSemicontinuous_mul_abs r) ht, isMinOn_univ_iff]
  refine forall_congr' fun u => ?_
  simp only [proxObjective, ← EReal.coe_add, EReal.coe_le_coe_iff, inv_inv, halfSquaredDist,
    Real.norm_eq_abs, sq_abs]
  rw [← sub_nonpos, ← sub_nonpos (a := r * |z| + _)]
  refine iff_of_eq (congrArg (fun v : ℝ => v ≤ 0) ?_)
  field_simp
  ring

theorem lassoCoordinateStep_eq_blockCoordinateStep [CompleteSpace K] (hr : 0 < r)
    (h : B (EuclideanSpace.single j 1) ≠ 0) :
    lassoCoordinateStep B b r w j =
      blockCoordinateStep (lassoSmooth B b) (fun _ z => ↑(r * |z|))
        (‖B (EuclideanSpace.single j 1)‖ ^ 2)⁻¹ w j := by
  have ht := inv_pos.mpr (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h))
  rw [lassoCoordinateStep, lassoCoordinateValue_of_ne_zero B b w j h,
    blockCoordinateStep_lasso B b hr ht, ← B.adjoint_inner_right,
    EuclideanSpace.inner_single_left, map_one, one_mul, div_eq_inv_mul, div_eq_inv_mul]

end Optimlib
