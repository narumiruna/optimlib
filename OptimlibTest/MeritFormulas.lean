/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section MeritFormulas

local notation "Ray" => EuclideanSpace ℝ (Fin 0)
local notation "svec" => (WithLp.toLp 2 : ℝ × Ray → WithLp 2 (ℝ × Ray))

theorem fb_gradient_origin :
    socFBGradX (svec (0, 0)) 0 = 0 ∧ socFBGradY (svec (0, 0)) 0 = 0 :=
  socFBGrad_zero_zero

/-- The two scalar partial derivatives, with the zero value at the origin. -/
theorem fb_gradient_fin_zero (a b : ℝ) :
    let r := Real.sqrt (a ^ 2 + b ^ 2)
    let φ := r - a - b
    socFBGradX (svec (a, 0)) (svec (b, 0)) = svec ((a / r - 1) * φ, 0) ∧
    socFBGradY (svec (a, 0)) (svec (b, 0)) = svec ((b / r - 1) * φ, 0) := by
  intro r φ
  by_cases h : a ^ 2 + b ^ 2 = 0
  · rw [add_eq_zero_iff_of_nonneg_left (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff,
      sq_eq_zero_iff] at h
    simp [φ, r, h.1, h.2]
    exact fb_gradient_origin
  have hr : r ≠ 0 := (Real.sqrt_pos.mpr
    ((add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne (Ne.symm h))).ne'
  have hz : socFBRoot (svec (a, 0)) (svec (b, 0)) = svec (r, 0) := by
    rw [socFBRoot, socJordanSqrt, socSpectralMap_of_snd_eq_zero _ _ (Subsingleton.elim _ _)]
    simp [r]
  have hφ : socFischerBurmeister (svec (a, 0)) (svec (b, 0)) = svec (φ, 0) := by
    rw [socFischerBurmeister_eq, hz]
    apply WithLp.ofLp_injective
    simp [φ, sub_add_eq_sub_sub]
  have ha := congrArg WithLp.fst (socFBAux_spec (svec (a, 0)) (svec (b, 0))).1
  rw [hz, hφ] at ha
  simp [socJordanProduct] at ha
  have he : (socFBAux (svec (a, 0)) (svec (b, 0))).fst = φ / r :=
    (eq_div_iff hr).mpr ((mul_comm _ _).trans ha)
  constructor <;> apply WithLp.ofLp_injective <;> apply Prod.ext
  · simp [socFBGradX, hφ, socJordanProduct, he]
    ring
  · exact Subsingleton.elim _ _
  · simp [socFBGradY, hφ, socJordanProduct, he]
    ring
  · exact Subsingleton.elim _ _

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- A point on the vector axis has an interior root equal to the Jordan unit. -/
theorem fb_gradient_interior :
    socFBGradX (vec (0, 1)) 0 = vec (-2, 2) ∧
    socFBGradY (vec (0, 1)) 0 = vec (-1, 1) := by
  have h : socSquare (vec (0, 1)) + socSquare 0 ∈ interior (secondOrderCone ℝ : Set V) := by
    norm_num [mem_interior_secondOrderCone]
  have hz : socFBRoot (vec (0, 1)) 0 = socUnit ℝ := by
    apply socJordanSqrt_unique (by simp [socUnit])
    apply WithLp.ofLp_injective
    norm_num [socSquare, socJordanProduct, socUnit, Real.inner_apply]
  have hi := socJordanMul_isInvertible_of_mem_interior (z := socUnit ℝ)
    (by simp [mem_interior_secondOrderCone, socUnit])
  have he (v : V) : (socJordanMul (socUnit ℝ)).inverse v = v :=
    hi.inverse_apply_eq.mpr (socJordanProduct_socUnit_left v).symm
  obtain ⟨hx, hy⟩ := socFBGrad_of_mem_interior h
  rw [hx, hy, socFischerBurmeister_eq, hz, he]
  constructor <;> apply WithLp.ofLp_injective <;>
    norm_num [socJordanProduct, socUnit, Real.inner_apply]

private theorem fb_singular_root : socFBRoot (vec (-1, -1)) 0 = vec (1, 1) := by
  apply socJordanSqrt_unique (by simp)
  apply WithLp.ofLp_injective
  norm_num [socSquare, socJordanProduct, Real.inner_apply]

/-- The negative boundary ray gives a nonzero singular residual. -/
theorem fb_gradient_singular :
    socFBGradX (vec (-1, -1)) 0 = vec (-4, -4) ∧
    socFBGradY (vec (-1, -1)) 0 = vec (-2, -2) := by
  have h : socSquare (vec (-1, -1)) + socSquare 0 ∉ interior (secondOrderCone ℝ : Set V) := by
    norm_num [mem_interior_secondOrderCone, norm_smul, Real.norm_eq_abs]
  have hne : (vec (-1, -1), (0 : V)) ≠ (0, 0) := by
    intro he
    have hf := congrArg WithLp.fst (congrArg Prod.fst he)
    norm_num at hf
  obtain ⟨hx, hy⟩ := socFBGrad_of_notMem_interior hne h
  rw [hx, hy, socFischerBurmeister_eq, fb_singular_root]
  constructor <;> apply WithLp.ofLp_injective <;> norm_num

/-- The inverse in the interior formula does not exist at this nonzero input. -/
theorem fb_singular_not_invertible :
    ¬ (socJordanMul (socFBRoot (vec (-1, -1)) 0)).IsInvertible := by
  rw [fb_singular_root]
  intro hi
  have h : socJordanMul (vec (1, 1)) (vec (1, -1)) = 0 := by
    apply WithLp.ofLp_injective
    norm_num [socJordanProduct, Real.inner_apply]
  have hf := congrArg WithLp.fst (hi.bijective.1 (h.trans (map_zero _).symm))
  norm_num at hf

end MeritFormulas

end Optimlib.Examples

#print axioms Optimlib.socSquare_mem_interior_iff_of_mem
#print axioms Optimlib.socJordanMul_isInvertible_of_mem_interior
#print axioms Optimlib.socFBRoot_of_notMem_interior
#print axioms Optimlib.socFBGrad_zero_zero
#print axioms Optimlib.socFBGrad_of_mem_interior
#print axioms Optimlib.socFBGrad_of_notMem_interior
#print axioms Optimlib.Examples.fb_gradient_origin
#print axioms Optimlib.Examples.fb_gradient_fin_zero
#print axioms Optimlib.Examples.fb_gradient_interior
#print axioms Optimlib.Examples.fb_gradient_singular
#print axioms Optimlib.Examples.fb_singular_not_invertible
