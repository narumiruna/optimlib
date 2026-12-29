/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.EqualityConstrainedNewton
public import Optimlib.Analysis.LocalHessian
public import Optimlib.Problem.ConicProgram

/-!
# A dual certificate from one equality-constrained Newton solve

For the objective `t • c` plus a barrier, the Newton multiplier has the
opposite sign to the conic dual variable. The certificate uses the direction
at the *current* point; taking a primal step is not necessary.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A barrier for a proper cone, with the extra identities needed to convert
a local norm estimate to a dual cone certificate. No rank assumption on a
constraint operator or initial point is part of this predicate. -/
structure ConicBarrier (K : ProperCone ℝ E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (ν : ℝ) : Prop where
  one_le : 1 ≤ ν
  hessian : HasLocalHessian (interior (K : Set E)) φ H
  pos : HessianPosOn (interior (K : Set E)) H
  mixed : MixedSelfConcordantOn (interior (K : Set E)) H
  dikin : DikinOn (interior (K : Set E)) H
  radial : ∀ x ∈ interior (K : Set E), H x x = -gradient φ x
  degree : ∀ x ∈ interior (K : Set E), -⟪gradient φ x, x⟫ = ν
  cone_bound : ∀ x ∈ interior (K : Set E), ∀ z ∈ K, localNorm (H x) z ≤ -⟪gradient φ x, z⟫

/-- The pair is specified only at points where the block system is solvable. -/
def pathPair (A : E →L[ℝ] F) (c : E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (t : ℝ) (x : E) : E × F :=
  Classical.epsilon fun p : E × F =>
    EqualityNewtonDirection A (H x) (t • c + gradient φ x) p.1 p.2

def pathDecrement (A : E →L[ℝ] F) (c : E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (t : ℝ) (x : E) : ℝ :=
  localNorm (H x) (pathPair A c φ H t x).1

/-- Opposite sign to the multiplier of `EqualityNewtonDirection`. -/
def pathDual (A : E →L[ℝ] F) (c : E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (t : ℝ) (x : E) : F :=
  -(t⁻¹ • (pathPair A c φ H t x).2)

namespace ConicBarrier

variable {K : ProperCone ℝ E} {φ : E → ℝ} {H : E → E →L[ℝ] E} {ν : ℝ}
  {A : E →L[ℝ] F} {b : F} {c x d : E} {t : ℝ} {u : F}
  (h : ConicBarrier K φ H ν)

include h

theorem pair_spec (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (c : E) (t : ℝ) :
    EqualityNewtonDirection A (H x) (t • c + gradient φ x)
      (pathPair A c φ H t x).1 (pathPair A c φ H t x).2 :=
  Classical.epsilon_spec (existsUnique_equalityNewtonDirection hA
    (fun v _ hv => h.pos x hx v hv) (t • c + gradient φ x)).exists

theorem pair_eq (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (hd : EqualityNewtonDirection A (H x) (t • c + gradient φ x) d u) :
    pathPair A c φ H t x = (d, u) :=
  (existsUnique_equalityNewtonDirection hA (fun v _ hv => h.pos x hx v hv)
    (t • c + gradient φ x)).unique (h.pair_spec hA hx c t) hd

theorem radial_norm (hx : x ∈ interior (K : Set E)) :
    localNorm (H x) x = Real.sqrt ν := by
  rw [localNorm, h.radial x hx, inner_neg_left, h.degree x hx]

theorem gradient_bound (hx : x ∈ interior (K : Set E)) (d : E) :
    |⟪gradient φ x, d⟫| ≤ Real.sqrt ν * localNorm (H x) d := by
  simpa only [h.radial x hx, inner_neg_left, abs_neg, h.radial_norm hx] using
    h.hessian.cauchy_schwarz hx x d

/-- In particular the sign of the multiplier is fixed by the conic slack. -/
theorem slack (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (ht : 0 < t) (c : E) :
    t • (c - A.adjoint (pathDual A c φ H t x)) =
      -(gradient φ x + H x (pathPair A c φ H t x).1) := by
  rw [pathDual, map_neg, map_smul, smul_sub, smul_neg, smul_inv_smul₀ ht.ne']
  have hs := (h.pair_spec hA hx c t).stationarity
  rw [eq_sub_iff_add_eq'.mpr hs]
  abel

theorem dual_feasible (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (ht : 0 < t) (hl : pathDecrement A c φ H t x ≤ 1) :
    pathDual A c φ H t x ∈ conicDualFeasible K A c := by
  apply ProperCone.mem_innerDual.mpr
  intro z hz
  rw [real_inner_comm]
  apply nonneg_of_mul_nonneg_right _ ht
  rw [← real_inner_smul_left, h.slack hA hx ht c, inner_neg_left, inner_add_left]
  have hcs := h.hessian.cauchy_schwarz hx (pathPair A c φ H t x).1 z
  have hle := (le_abs_self _).trans (hcs.trans
    (mul_le_of_le_one_left (localNorm_nonneg _ _) (show
      localNorm (H x) (pathPair A c φ H t x).1 ≤ 1 from hl)))
  linarith only [hle, h.cone_bound x hx z hz]

/-- The correction to the central gap is a signed linear term. -/
theorem gap_eq (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (hb : A x = b) (ht : 0 < t) (c : E) :
    t * (⟪c, x⟫ - ⟪b, pathDual A c φ H t x⟫) =
      ν + ⟪gradient φ x, (pathPair A c φ H t x).1⟫ := by
  rw [conic_gap_eq (K := K) (A := A) (x := x) (b := b) ⟨hb, interior_subset hx⟩,
    ← real_inner_smul_left, h.slack hA hx ht c, inner_neg_left, inner_add_left,
    h.hessian.symm x hx _ x, h.radial x hx, inner_neg_right,
    real_inner_comm (gradient φ x) (pathPair A c φ H t x).1]
  linarith only [h.degree x hx]

/-- A computable upper bound on suboptimality, without primal attainment. -/
theorem gap_bounds (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (hb : A x = b) (ht : 0 < t) (hl : pathDecrement A c φ H t x ≤ 1) :
    0 ≤ ⟪c, x⟫ - ⟪b, pathDual A c φ H t x⟫ ∧
    ⟪c, x⟫ - ⟪b, pathDual A c φ H t x⟫ ≤ (ν + Real.sqrt ν * pathDecrement A c φ H t x) / t := by
  refine ⟨sub_nonneg.mpr (conic_weak_duality ⟨hb, interior_subset hx⟩
    (h.dual_feasible hA hx ht hl)), ?_⟩
  rw [le_div_iff₀ ht, mul_comm, h.gap_eq hA hx hb ht]
  exact add_le_add_right ((le_abs_self _).trans (h.gradient_bound hx _)) _

theorem suboptimality (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (hb : A x = b) (ht : 0 < t) (hl : pathDecrement A c φ H t x ≤ 1)
    {z : E} (hz : z ∈ conicFeasible K A b) :
    ⟪c, x⟫ - ⟪c, z⟫ ≤ (ν + Real.sqrt ν * pathDecrement A c φ H t x) / t :=
  (sub_le_sub_left (conic_weak_duality hz (h.dual_feasible hA hx ht hl)) _).trans
    (h.gap_bounds hA hx hb ht hl).2

theorem exact_center (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (hb : A x = b) (ht : 0 < t) (hl : pathDecrement A c φ H t x = 0) :
    (pathPair A c φ H t x).1 = 0 ∧ ⟪c, x⟫ - ⟪b, pathDual A c φ H t x⟫ = ν / t := by
  have hd : (pathPair A c φ H t x).1 = 0 := by
    by_contra hd
    exact (h.pos.localNorm_pos hx hd).ne' hl
  refine ⟨hd, ?_⟩
  rw [eq_div_iff ht.ne', mul_comm, h.gap_eq hA hx hb ht, hd, inner_zero_right, add_zero]

end ConicBarrier

end

end Optimlib
