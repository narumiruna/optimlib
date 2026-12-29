/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.Inequality
public import Optimlib.Analysis.Averaged
public import Optimlib.Cone.Moreau

/-!
# Metric projection and the natural residual

The projection is the unique nearest point selected in `isVISolution_iff_projection_eq`.
In particular, a zero of the residual implies feasibility, even if the residual was
evaluated outside the constraint set.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {C : Set H}
  {F : H → H} {t : ℝ}

/-- Strong monotonicity of the operator on `C`. The case `μ = 0` is monotonicity. -/
def IsStronglyMonotoneOn (C : Set H) (F : H → H) (μ : ℝ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, μ * ‖x - y‖ ^ 2 ≤ ⟪F x - F y, x - y⟫

variable [CompleteSpace H] (hne : C.Nonempty) (hcl : IsClosed C) (hc : Convex ℝ C)

/-- Metric projection onto a nonempty closed convex set. -/
noncomputable def metricProjection (z : H) : H :=
  (existsUnique_nearestPoint hne hcl hc z).choose

theorem metricProjection_eq_iff (z p : H) : metricProjection hne hcl hc z = p ↔
    p ∈ C ∧ ∀ y ∈ C, 0 ≤ ⟪p - z, y - p⟫ := by
  rw [metricProjection, ExistsUnique.choose_eq_iff, mem_minimizers_halfSquaredDist_iff hc]

theorem metricProjection_mem (z : H) : metricProjection hne hcl hc z ∈ C :=
  ((metricProjection_eq_iff hne hcl hc z _).mp rfl).1

theorem metricProjection_inner (z : H) {y : H} (hy : y ∈ C) :
    0 ≤ ⟪metricProjection hne hcl hc z - z, y - metricProjection hne hcl hc z⟫ :=
  ((metricProjection_eq_iff hne hcl hc z _).mp rfl).2 _ hy

theorem metricProjection_of_mem {z : H} (hz : z ∈ C) : metricProjection hne hcl hc z = z :=
  (metricProjection_eq_iff hne hcl hc z _).mpr ⟨hz, by simp⟩

theorem isFirmlyNonexpansive_metricProjection :
    IsFirmlyNonexpansive (metricProjection hne hcl hc) := by
  intro x y
  have h := metricProjection_inner hne hcl hc x (metricProjection_mem hne hcl hc y)
  have k := metricProjection_inner hne hcl hc y (metricProjection_mem hne hcl hc x)
  rw [← neg_sub (metricProjection hne hcl hc x), inner_neg_right] at h
  rw [real_inner_comm, ← real_inner_self_eq_norm_sq]
  rw [inner_sub_left] at h k
  rw [inner_sub_left, inner_sub_left]
  linarith

theorem lipschitzWith_metricProjection : LipschitzWith 1 (metricProjection hne hcl hc) :=
  (isFirmlyNonexpansive_metricProjection hne hcl hc).lipschitz

theorem metricProjection_cone (K : ProperCone ℝ H) (z : H) :
    metricProjection ⟨0, K.zero_mem⟩ K.isClosed K.convex z = coneProjection K z := by
  unfold metricProjection
  rw [ExistsUnique.choose_eq_iff]
  exact (mem_minimizers_iff_coneProjection K z _).mpr rfl

/-- The same projection is used in both the forward step and the residual. -/
noncomputable def viStep (F : H → H) (t : ℝ) (x : H) : H :=
  metricProjection hne hcl hc (x - t • F x)

noncomputable def naturalResidual (F : H → H) (t : ℝ) (x : H) : H :=
  x - viStep hne hcl hc F t x

theorem continuousOn_viStep (hF : ContinuousOn F C) (t : ℝ) :
    ContinuousOn (viStep hne hcl hc F t) C :=
  (lipschitzWith_metricProjection hne hcl hc).continuous.comp_continuousOn
    (continuousOn_id.sub (hF.const_smul t))

theorem continuousOn_naturalResidual (hF : ContinuousOn F C) (t : ℝ) :
    ContinuousOn (naturalResidual hne hcl hc F t) C :=
  continuousOn_id.sub (continuousOn_viStep hne hcl hc hF t)

theorem naturalResidual_eq_zero_iff (ht : 0 < t) (F : H → H) (x : H) :
    naturalResidual hne hcl hc F t x = 0 ↔ IsVISolution C F x := by
  rw [naturalResidual, sub_eq_zero, eq_comm]
  exact (isVISolution_iff_projection_eq hne hcl hc ht F x).symm

theorem naturalResidual_cone (K : ProperCone ℝ H) (F : H → H) (t : ℝ) (x : H) :
    naturalResidual ⟨0, K.zero_mem⟩ K.isClosed K.convex F t x = x - coneProjection K (x - t • F x) := by
  unfold naturalResidual viStep
  rw [metricProjection_cone]

theorem naturalResidual_nonnegOrthant {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (t : ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    naturalResidual ⟨0, (nonnegOrthant ι).zero_mem⟩ (nonnegOrthant ι).isClosed
      (nonnegOrthant ι).convex F t x i = min (x i) (t * F x i) := by
  rw [naturalResidual_cone, coneProjection_nonnegOrthant]
  change x i - max (x i - t * F x i) 0 = _
  rcases le_total (x i) (t * F x i) with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), sub_zero, min_eq_left h]
  · rw [max_eq_left (sub_nonneg.mpr h), sub_sub_cancel, min_eq_right h]

end Optimlib
