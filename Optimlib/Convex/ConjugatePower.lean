module

public import Optimlib.Convex.DualNorm
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem fenchelConjugate_mul_normSq {a : ℝ} (ha : 0 < a) (u : H) :
    fenchelConjugate (fun x => ↑(a * ‖x‖ ^ 2 : ℝ)) u = ↑(‖u‖ ^ 2 / (4 * a) : ℝ) := by
  apply le_antisymm
  · refine fenchelConjugate_le_coe_iff.mpr fun x => EReal.coe_le_coe ?_
    have h := sq_nonneg ‖u - (2 * a) • x‖
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (by positivity)] at h
    field_simp
    linarith
  · refine le_trans ?_ (inner_sub_le_fenchelConjugate _ ((2 * a)⁻¹ • u) u)
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (by positivity), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    apply le_of_eq
    field_simp
    ring

theorem fenchelConjugate_normSq (u : H) :
    fenchelConjugate (fun x => ↑(‖x‖ ^ 2 : ℝ)) u = ↑(‖u‖ ^ 2 / 4 : ℝ) := by
  simpa using fenchelConjugate_mul_normSq zero_lt_one u

theorem fenchelConjugate_halfNormSq :
    fenchelConjugate (fun x : H => ↑(‖x‖ ^ 2 / 2 : ℝ)) =
      fun u => ↑(‖u‖ ^ 2 / 2 : ℝ) := by
  funext u
  simpa only [show (4 : ℝ) * 2⁻¹ = 2 by norm_num, div_eq_inv_mul] using
    fenchelConjugate_mul_normSq (a := 2⁻¹) (by norm_num) u

variable [FiniteDimensional ℝ H] (p : VectorNorm H)

theorem fenchelConjugate_vectorNorm :
    fenchelConjugate (fun x => (p x : EReal)) = convexIndicator {u | dualNorm p u ≤ 1} := by
  funext u
  by_cases hu : dualNorm p u ≤ 1
  · rw [convexIndicator_of_mem hu, ← EReal.coe_zero]
    apply le_antisymm
    · refine fenchelConjugate_le_coe_iff.mpr fun x => EReal.coe_le_coe ?_
      rw [sub_zero]
      exact (le_abs_self _).trans ((abs_inner_le_dualNorm_mul p u x).trans
        (mul_le_of_le_one_left (apply_nonneg p x) hu))
    · simpa using inner_sub_le_fenchelConjugate (fun x => (p x : EReal)) 0 u
  rw [convexIndicator_of_notMem hu]
  obtain ⟨x, hx, he⟩ := exists_inner_eq_dualNorm p u
  have hpos : 0 < ⟪u, x⟫ - p x := by
    rw [he, sub_pos]
    exact hx.trans_lt (not_le.mp hu)
  refine (EReal.eq_top_iff_forall_lt _).mpr fun b => ?_
  let t := (|b| + 1) / (⟪u, x⟫ - p x)
  refine lt_of_lt_of_le ?_ (inner_sub_le_fenchelConjugate _ (t • x) u)
  rw [real_inner_smul_right, map_smul_eq_mul, Real.norm_of_nonneg
    (show 0 ≤ t from div_nonneg (by positivity) hpos.le), ← EReal.coe_sub,
    EReal.coe_lt_coe_iff, ← mul_sub, show t * (⟪u, x⟫ - p x) = |b| + 1 from
      div_mul_cancel₀ _ hpos.ne']
  exact (le_abs_self _).trans_lt (lt_add_one _)

theorem fenchelConjugate_vectorNorm_rpow_div {r s : ℝ} (hrs : r.HolderConjugate s) :
    fenchelConjugate (fun x => ↑(p x ^ r / r : ℝ)) =
      fun u => ↑(dualNorm p u ^ s / s : ℝ) := by
  funext u
  have hu := apply_nonneg (dualNorm p) u
  apply le_antisymm
  · refine fenchelConjugate_le_coe_iff.mpr fun x => EReal.coe_le_coe ?_
    rw [sub_le_iff_le_add]
    exact (le_abs_self _).trans ((abs_inner_le_dualNorm_mul p u x).trans
      (by rw [mul_comm]; exact Real.young_inequality_of_nonneg (apply_nonneg p x) hu hrs))
  · obtain ⟨x, hx, he⟩ := exists_inner_eq_dualNorm p u
    let t := dualNorm p u ^ (s - 1)
    have ht : 0 ≤ t := Real.rpow_nonneg hu _
    have hy : t * dualNorm p u = t ^ r / r + dualNorm p u ^ s / s := by
      apply (Real.young_inequality_eq_iff_of_nonneg ht hu hrs).mpr
      rw [← Real.rpow_mul hu, hrs.symm.sub_one_mul_conj]
    have hle : p (t • x) ≤ t := by
      rw [map_smul_eq_mul, Real.norm_of_nonneg ht]
      exact mul_le_of_le_one_right ht hx
    refine le_trans ?_ (inner_sub_le_fenchelConjugate _ (t • x) u)
    rw [real_inner_smul_right, he, hy, ← EReal.coe_sub, EReal.coe_le_coe_iff,
      le_sub_iff_add_le, add_comm]
    exact add_le_add_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (apply_nonneg p _) hle hrs.nonneg) hrs.nonneg) _

end Optimlib
