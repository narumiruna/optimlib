/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Averaged
public import Optimlib.Analysis.Semismooth
public import Optimlib.Algorithm.Newton

/-!
# Newton matrices from firm maps

Firm nonexpansiveness passes to the entire Clarke Jacobian. In particular the
linearization of `x ↦ x - T (p - x)` is uniformly invertible, even if the
Lipschitz estimate for `T` alone gives no strict contraction.
-/

@[expose] public section

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.IsFirmlyNonexpansive

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T : H → H} {x : H} {V : H →L[ℝ] H}

theorem fderiv_bound (hf : IsFirmlyNonexpansive T) (hd : DifferentiableAt ℝ T x) (d : H) :
    ‖fderiv ℝ T x d‖ ^ 2 ≤ ⟪fderiv ℝ T x d, d⟫ := by
  have ht := hasRightDerivative_fderiv hd d
  unfold HasRightDerivative at ht
  apply le_of_tendsto_of_tendsto (ht.norm.pow 2) (ht.inner tendsto_const_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  have h := hf (x + t • d) x
  rw [add_sub_cancel_left, real_inner_smul_right] at h
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left]
  convert mul_le_mul_of_nonneg_left h (sq_nonneg t⁻¹) using 1
  field_simp

theorem clarkeJacobian_bound (hf : IsFirmlyNonexpansive T) (hv : V ∈ clarkeJacobian T x)
    (d : H) : ‖V d‖ ^ 2 ≤ ⟪V d, d⟫ := by
  let S : Set (H →L[ℝ] H) := {A | ‖A d‖ ^ 2 ≤ ⟪A d, d⟫}
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have hc : Convex ℝ S := by
    intro A hA B hB a b ha hb hab
    change ‖a • A d + b • B d‖ ^ 2 ≤ ⟪a • A d + b • B d, d⟫
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hn : ConvexOn ℝ Set.univ (fun v : H => ‖v‖ ^ 2) :=
      convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
    exact (hn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb))
  exact clarkeJacobian_subset_of_eventually hs hc
    (Eventually.of_forall fun _ hd => hf.fderiv_bound hd d) hv

theorem bJacobian_bound (hf : IsFirmlyNonexpansive T) (hv : V ∈ bJacobian T x)
    (d : H) : ‖V d‖ ^ 2 ≤ ⟪V d, d⟫ :=
  hf.clarkeJacobian_bound (bJacobian_subset_clarkeJacobian T x hv) d

theorem id_add_clarkeJacobian [CompleteSpace H] (hf : IsFirmlyNonexpansive T)
    (hv : V ∈ clarkeJacobian T x) :
    let A := ContinuousLinearMap.id ℝ H + V
    A.IsInvertible ∧ ‖A.inverse‖ ≤ 1 := by
  intro A
  have hco : ∀ d, 1 * ‖d‖ ^ 2 ≤ ⟪A d, d⟫ := by
    intro d
    change 1 * ‖d‖ ^ 2 ≤ ⟪d + V d, d⟫
    rw [inner_add_left, real_inner_self_eq_norm_sq, one_mul]
    exact le_add_of_nonneg_right ((sq_nonneg _).trans (hf.clarkeJacobian_bound hv d))
  have hi := isInvertible_of_uniform_inner_pos one_pos hco
  refine ⟨hi, A.inverse.opNorm_le_bound zero_le_one fun u => ?_⟩
  rw [one_mul]
  by_cases he : A.inverse u = 0
  · simp [he]
  have hb := (hco (A.inverse u)).trans (real_inner_le_norm _ _)
  rw [hi.self_apply_inverse, one_mul, sq] at hb
  exact (mul_le_mul_iff_left₀ (norm_pos_iff.mpr he)).mp hb

end Optimlib.IsFirmlyNonexpansive
