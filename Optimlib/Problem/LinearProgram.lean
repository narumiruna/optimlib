/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Farkas
public import Optimlib.Problem.ConicProgram
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Linear programs in standard form

Minimize `⟪c, x⟫` subject to `A x = b` and `0 ≤ x`. The dual maximizes `⟪b, y⟫`
subject to `0 ≤ c - A.adjoint y`. Closedness of a linear image of the orthant gives
primal attainment. Farkas' lemma then gives a complementary dual slack, without
assuming strict feasibility on either side. Both feasible sets agree with the
conic formulation on the nonnegative orthant.
-/

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/-- The feasible set of a standard-form linear program. -/
def lpFeasible (A : X →L[ℝ] Y) (b : Y) : Set X := {x | A x = b ∧ 0 ≤ x}

/-- A dual variable is free in sign, but its slack must be nonnegative. -/
def lpDualFeasible (A : X →L[ℝ] Y) (c : X) : Set Y := {y | 0 ≤ c - A.adjoint y}

variable {A : EuclideanSpace ℝ ι →L[ℝ] Y} {b y : Y} {c x : EuclideanSpace ℝ ι}

omit [FiniteDimensional ℝ Y] [Fintype ι] in
theorem mem_lpFeasible_iff : x ∈ lpFeasible A b ↔ A x = b ∧ 0 ≤ x := Iff.rfl

theorem mem_lpDualFeasible_iff : y ∈ lpDualFeasible A c ↔ 0 ≤ c - A.adjoint y := Iff.rfl

/-- The primal-dual gap is the inner product with the dual slack. -/
theorem lp_gap_eq (hx : x ∈ lpFeasible A b) (c : X) (y : Y) :
    ⟪c, x⟫ - ⟪b, y⟫ = ⟪c - A.adjoint y, x⟫ := by
  rw [inner_sub_left, A.adjoint_inner_left, hx.1, real_inner_comm y b]

/-- Every dual feasible value is a lower bound on every primal feasible value. -/
theorem lp_weak_duality (hx : x ∈ lpFeasible A b) (hy : y ∈ lpDualFeasible A c) :
    ⟪b, y⟫ ≤ ⟪c, x⟫ := by
  rw [← sub_nonneg, lp_gap_eq hx]
  have h : x ∈ ProperCone.innerDual (nonnegOrthant ι : Set X) := by
    rw [innerDual_nonnegOrthant]
    exact (mem_nonnegOrthant x).mpr hx.2
  exact ProperCone.mem_innerDual.mp h ((mem_nonnegOrthant _).mpr hy)

/-- A feasible pair with equal values certifies both optima. -/
theorem lp_optimal_of_eq (hx : x ∈ lpFeasible A b) (hy : y ∈ lpDualFeasible A c)
    (heq : ⟪c, x⟫ = ⟪b, y⟫) :
    x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b) ∧
      y ∈ minimizers (fun w => -⟪b, w⟫) (lpDualFeasible A c) := by
  refine ⟨⟨hx, fun z hz => heq.le.trans (lp_weak_duality hz hy)⟩, hy, ?_⟩
  exact fun w hw => neg_le_neg ((lp_weak_duality hx hw).trans heq.le)

section Primal

omit [FiniteDimensional ℝ Y]

/-- The attainable costs form a closed set: take the slice at `b` of the image
of the nonnegative orthant under `x ↦ (A x, ⟪c, x⟫)`. -/
theorem isClosed_lp_values (A : X →L[ℝ] Y) (b : Y) (c : X) :
    IsClosed ((fun x => ⟪c, x⟫) '' lpFeasible A b) := by
  let B := A.prod (innerSL ℝ c)
  have heq : (fun x => ⟪c, x⟫) '' lpFeasible A b =
      (fun t => (b, t)) ⁻¹' (B '' Set.Ici 0) := by
    ext t
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx.2, Prod.ext hx.1 rfl⟩
    · rintro ⟨x, hx, h⟩
      exact ⟨x, ⟨congrArg Prod.fst h, hx⟩, congrArg Prod.snd h⟩
  rw [heq]
  exact (isClosed_image_nonneg B).preimage (continuous_const.prodMk continuous_id)

/-- A feasible linear program bounded below attains its infimum. -/
theorem lp_minimizers_nonempty (hne : (lpFeasible A b).Nonempty)
    (hb : BddBelow ((fun x => ⟪c, x⟫) '' lpFeasible A b)) :
    (minimizers (fun x => ⟪c, x⟫) (lpFeasible A b)).Nonempty := by
  obtain ⟨⟨x, hx, heq⟩, hmin⟩ := (isClosed_lp_values A b c).isLeast_csInf (hne.image _) hb
  exact ⟨x, hx, fun z hz => heq.le.trans (hmin ⟨z, hz, rfl⟩)⟩

/-- If `d + t • x` is nonnegative, increase `t` to a positive scalar and scale
back to the feasible slice. Thus `d` cannot decrease the cost at an optimum. -/
private theorem lp_inner_nonneg_of_shift
    (hx : x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b))
    {d : X} (hd : A d = 0) {t : ℝ} (ht : 0 ≤ d + t • x) : 0 ≤ ⟪c, d⟫ := by
  let r := max t 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hz : r⁻¹ • (d + r • x) ∈ lpFeasible A b := by
    constructor
    · rw [map_smul, map_add, map_smul, hd, zero_add, hx.1.1, inv_smul_smul₀ hr.ne']
    · intro i
      exact mul_nonneg (inv_nonneg.mpr hr.le) ((ht i).trans
        (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left t 1) (hx.1.2 i)) _))
  have h : ⟪c, x⟫ ≤ ⟪c, r⁻¹ • (d + r • x)⟫ := hx.2 hz
  rwa [real_inner_smul_right, le_inv_mul_iff₀ hr, inner_add_right, real_inner_smul_right,
    le_add_iff_nonneg_left] at h

end Primal

/-- At a primal optimum, Farkas' lemma gives a nonnegative slack `s` orthogonal
to `x` such that `c - s` lies in the range of the adjoint. -/
theorem lp_exists_dual_of_mem_minimizers
    (hx : x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b)) :
    ∃ y ∈ lpDualFeasible A c, ⟪c, x⟫ = ⟪b, y⟫ := by
  -- Projecting onto the kernel eliminates the free variable `y` from `s + A* y = c`.
  let P := A.ker.orthogonalProjectionOnto
  let B : X →L[ℝ] WithLp 2 (A.ker × ℝ) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ A.ker ℝ).symm.toContinuousLinearMap.comp
      (P.prod (innerSL ℝ x))
  have hB (u : WithLp 2 (A.ker × ℝ)) : B.adjoint u = (u.fst : X) + u.snd • x := by
    apply ext_inner_left ℝ
    intro z
    rw [B.adjoint_inner_right, WithLp.prod_inner_apply, inner_add_right, real_inner_smul_right]
    change ⟪P z, u.fst⟫ + ⟪⟪x, z⟫, u.snd⟫ = _
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, Real.inner_apply,
      real_inner_comm x z, mul_comm]
  have hs : ∃ s, 0 ≤ s ∧ B s = WithLp.toLp 2 (P c, 0) := by
    apply (farkas_iff B _).mpr
    intro u hu
    rw [hB] at hu
    rw [WithLp.prod_inner_apply]
    change 0 ≤ ⟪P c, u.fst⟫ + ⟪(0 : ℝ), u.snd⟫
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, inner_zero_left, add_zero]
    exact lp_inner_nonneg_of_shift hx u.fst.property hu
  obtain ⟨s, hs, heq⟩ := hs
  rw [WithLp.ext_iff, Prod.ext_iff] at heq
  obtain ⟨hp, ho⟩ : P s = P c ∧ ⟪x, s⟫ = 0 := heq
  have hrange : c - s ∈ A.adjoint.range := by
    rw [← A.adjoint_toLinearMap, ← A.toLinearMap.orthogonal_ker,
      ← Submodule.orthogonalProjectionOnto_eq_zero_iff, map_sub, hp, sub_self]
  obtain ⟨y, hy⟩ := hrange
  have hslack : c - A.adjoint y = s := by rw [show A.adjoint y = c - s from hy, sub_sub_cancel]
  refine ⟨y, mem_lpDualFeasible_iff.mpr (hslack.symm ▸ hs), sub_eq_zero.mp ?_⟩
  rw [lp_gap_eq hx.1, hslack, real_inner_comm, ho]

/-- Strong duality and attainment on both sides, with no strict feasibility assumption. -/
theorem lp_strong_duality (hne : (lpFeasible A b).Nonempty)
    (hb : BddBelow ((fun x => ⟪c, x⟫) '' lpFeasible A b)) :
    ∃ x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b),
      ∃ y ∈ minimizers (fun w => -⟪b, w⟫) (lpDualFeasible A c), ⟪c, x⟫ = ⟪b, y⟫ := by
  obtain ⟨x, hx⟩ := lp_minimizers_nonempty hne hb
  obtain ⟨y, hy, heq⟩ := lp_exists_dual_of_mem_minimizers hx
  exact ⟨x, hx, y, (lp_optimal_of_eq hx.1 hy heq).2, heq⟩

/-- A finite extended optimal value implies feasibility and is attained on both sides. -/
theorem lp_strong_duality_of_optimalValue {p : ℝ}
    (hp : optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = p) :
    ∃ x ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b),
      ∃ y ∈ minimizers (fun w => -⟪b, w⟫) (lpDualFeasible A c), ⟪c, x⟫ = p ∧ ⟪b, y⟫ = p := by
  have hne : (lpFeasible A b).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, optimalValue_empty] at hp
    exact EReal.coe_ne_top p hp.symm
  have hb : BddBelow ((fun x => ⟪c, x⟫) '' lpFeasible A b) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (le_optimalValue_iff.mp hp.ge x hx)
  obtain ⟨x, hx, y, hy, heq⟩ := lp_strong_duality hne hb
  have hxp : ⟪c, x⟫ = p :=
    EReal.coe_eq_coe_iff.mp ((mem_minimizers_iff_optimalValue.mp hx).2.symm.trans hp)
  exact ⟨x, hx, y, hy, hxp, heq.symm.trans hxp⟩

omit [FiniteDimensional ℝ Y] in
theorem conicFeasible_nonnegOrthant (A : EuclideanSpace ℝ ι →L[ℝ] Y) (b : Y) :
    conicFeasible (nonnegOrthant ι) A b = lpFeasible A b := by
  ext x
  rw [mem_lpFeasible_iff]
  change (A x = b ∧ x ∈ nonnegOrthant ι) ↔ _
  exact and_congr_right fun _ => mem_nonnegOrthant x

theorem conicDualFeasible_nonnegOrthant (A : X →L[ℝ] Y) (c : X) :
    conicDualFeasible (nonnegOrthant ι) A c = lpDualFeasible A c := by
  ext y
  rw [mem_lpDualFeasible_iff]
  change c - A.adjoint y ∈ ProperCone.innerDual (nonnegOrthant ι : Set _) ↔ 0 ≤ c - A.adjoint y
  rw [innerDual_nonnegOrthant]
  exact mem_nonnegOrthant _

end Optimlib
