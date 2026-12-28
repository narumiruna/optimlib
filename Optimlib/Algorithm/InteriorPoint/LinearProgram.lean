/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.LinearProgram
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Logarithmic barrier and central equations for linear programs

For `A x = b`, `A* y + s = c`, we keep the slack `s` explicitly. Strict feasibility
means positivity in every coordinate, not the strict order of the product space.
A central triple certifies a barrier minimum and has duality gap `n μ`. Surjectivity
of `A` is needed for the unique Newton solve, not for these identities.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

/-- Primal variable, equality multiplier and dual slack, in that order. -/
@[ext] structure LPPoint (ι Y : Type*) where
  x : EuclideanSpace ℝ ι
  y : Y
  s : EuclideanSpace ℝ ι

variable {ι : Type*} [Fintype ι]
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

local notation "X" => EuclideanSpace ℝ ι

/-- Strictly positive part of the affine slice, the domain of the barrier problem. -/
def lpBarrierDomain (A : X →L[ℝ] Y) (b : Y) : Set X := {x | A x = b ∧ ∀ i, 0 < x i}

/-- The negative log barrier, used only on coordinatewise positive vectors. -/
noncomputable def lpLogBarrier (x : X) : ℝ := -∑ i, Real.log (x i)

/-- Directional derivative on the positive orthant. -/
theorem hasDerivAt_lpLogBarrier {x : X} (hx : ∀ i, 0 < x i) (v : X) :
    HasDerivAt (fun t : ℝ => lpLogBarrier (x + t • v)) (-(∑ i, v i / x i)) 0 := by
  have h (i : ι) : HasDerivAt (fun t : ℝ => Real.log (x i + t * v i)) (v i / x i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)).log
      (by simpa using (hx i).ne')
  exact (HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)).fun_neg

/-- Strict feasibility witnesses for both sides of a standard-form LP. -/
structure LPStrictFeasible (A : X →L[ℝ] Y) (b : Y) (c : X) (z : LPPoint ι Y) : Prop where
  primal : A z.x = b
  slack : z.s = c - A.adjoint z.y
  x_pos : ∀ i, 0 < z.x i
  s_pos : ∀ i, 0 < z.s i

/-- Central equations at a positive barrier parameter in positive dimension. -/
structure LPCentral (A : X →L[ℝ] Y) (b : Y) (c : X) (μ : ℝ) (z : LPPoint ι Y) : Prop
    extends LPStrictFeasible A b c z where
  card_pos : 0 < Fintype.card ι
  param_pos : 0 < μ
  product : ∀ i, z.x i * z.s i = μ

variable {A : EuclideanSpace ℝ ι →L[ℝ] Y} {b : Y} {c : EuclideanSpace ℝ ι}
variable {μ : ℝ} {z : LPPoint ι Y}

theorem LPStrictFeasible.primal_feasible (h : LPStrictFeasible A b c z) :
    z.x ∈ lpFeasible A b := mem_lpFeasible_iff.mpr ⟨h.primal, fun i => (h.x_pos i).le⟩

theorem LPStrictFeasible.dual_feasible (h : LPStrictFeasible A b c z) :
    z.y ∈ lpDualFeasible A c := by
  rw [mem_lpDualFeasible_iff, ← h.slack]
  exact fun i => (h.s_pos i).le

theorem LPStrictFeasible.gap_eq_sum (h : LPStrictFeasible A b c z) :
    ⟪c, z.x⟫ - ⟪b, z.y⟫ = ∑ i, z.x i * z.s i := by
  rw [lp_gap_eq h.primal_feasible, ← h.slack, real_inner_comm, PiLp.inner_apply]
  simp only [Real.inner_apply]

theorem LPCentral.gap_eq (h : LPCentral A b c μ z) :
    ⟪c, z.x⟫ - ⟪b, z.y⟫ = Fintype.card ι * μ := by
  simp [h.gap_eq_sum, h.product]

theorem LPCentral.gap_pos (h : LPCentral A b c μ z) :
    0 < ⟪c, z.x⟫ - ⟪b, z.y⟫ := by
  rw [h.gap_eq]
  exact mul_pos (Nat.cast_pos.mpr h.card_pos) h.param_pos

/-- The central equations give the barrier stationarity identity `sᵢ = μ / xᵢ`. -/
theorem LPCentral.slack_eq_div (h : LPCentral A b c μ z) (i : ι) :
    z.s i = μ / z.x i := (eq_div_iff (h.x_pos i).ne').mpr ((mul_comm _ _).trans (h.product i))

/-- The derivative of the barrier objective vanishes in every feasible direction. -/
theorem LPCentral.stationary (h : LPCentral A b c μ z) {v : X} (hv : A v = 0) :
    HasDerivAt (fun t : ℝ => ⟪c, z.x + t • v⟫ + μ * lpLogBarrier (z.x + t • v)) 0 0 := by
  have he : ⟪c, v⟫ = μ * ∑ i, v i / z.x i := by
    rw [show c = z.s + A.adjoint z.y by rw [h.slack, sub_add_cancel], inner_add_left,
      A.adjoint_inner_left, hv, inner_zero_right, add_zero, PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.inner_apply, h.slack_eq_div]
    ring
  have hc : HasDerivAt (fun t : ℝ => ⟪c, z.x + t • v⟫) ⟪c, v⟫ 0 := by
    simpa only [inner_add_right, real_inner_smul_right, one_mul] using
      (((hasDerivAt_id' (0 : ℝ)).mul_const ⟪c, v⟫).const_add ⟪c, z.x⟫)
  simpa only [he, mul_neg, add_neg_cancel] using
    hc.fun_add ((hasDerivAt_lpLogBarrier h.x_pos v).const_mul μ)

/-- On the positive affine slice, the supporting inequality for `log` turns
stationarity into a global certificate for the barrier objective. -/
theorem LPCentral.mem_minimizers (h : LPCentral A b c μ z) :
    z.x ∈ minimizers (fun x => ⟪c, x⟫ + μ * lpLogBarrier x) (lpBarrierDomain A b) := by
  refine ⟨⟨h.primal, h.x_pos⟩, ?_⟩
  intro w hw
  have hcost : ⟪c, w⟫ - ⟪c, z.x⟫ = ∑ i, z.s i * (w i - z.x i) := by
    rw [← inner_sub_right, show c = z.s + A.adjoint z.y by rw [h.slack, sub_add_cancel],
      inner_add_left, A.adjoint_inner_left, map_sub, hw.1, h.primal, sub_self, inner_zero_right,
      add_zero, PiLp.inner_apply]
    simp only [Real.inner_apply, PiLp.sub_apply]
  have hlog (i : ι) : μ * (Real.log (w i) - Real.log (z.x i)) ≤ z.s i * (w i - z.x i) := by
    rw [← Real.log_div (hw.2 i).ne' (h.x_pos i).ne', h.slack_eq_div]
    refine (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
      (div_pos (hw.2 i) (h.x_pos i))) h.param_pos.le).trans_eq ?_
    field_simp [(h.x_pos i).ne']
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hlog i
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← hcost] at hsum
  change ⟪c, z.x⟫ + μ * lpLogBarrier z.x ≤ ⟪c, w⟫ + μ * lpLogBarrier w
  unfold lpLogBarrier
  linarith only [hsum]

/-! ## The feasible Newton system -/

/-- Linearize `xᵢ sᵢ = ν` while preserving the two affine equations. -/
structure LPNewtonDirection (A : X →L[ℝ] Y) (z : LPPoint ι Y) (ν : ℝ) (d : LPPoint ι Y) : Prop where
  primal : A d.x = 0
  dual : A.adjoint d.y + d.s = 0
  linearized : ∀ i, z.s i * d.x i + z.x i * d.s i = ν - z.x i * z.s i

private theorem lp_direction_orthogonal {u v : X} {w : Y}
    (hu : A u = 0) (hv : A.adjoint w + v = 0) : ∑ i, u i * v i = 0 := by
  have h : ⟪u, A.adjoint w + v⟫ = 0 := by rw [hv, inner_zero_right]
  rw [inner_add_right, A.adjoint_inner_right, hu, inner_zero_left, zero_add,
    PiLp.inner_apply] at h
  simpa only [Real.inner_apply] using h

/-- The second-order correction has zero sum even for noncentral iterates. -/
theorem LPNewtonDirection.orthogonal {ν : ℝ} {d : LPPoint ι Y}
    (hd : LPNewtonDirection A z ν d) : ∑ i, d.x i * d.s i = 0 :=
  lp_direction_orthogonal hd.primal hd.dual

private noncomputable def lpNewtonMap (A : X →L[ℝ] Y) (z : LPPoint ι Y) :
    (X × Y × X) →ₗ[ℝ] (X × Y × X) where
  toFun d := (A.adjoint d.2.1 + d.2.2, A d.1,
    WithLp.toLp 2 fun i => z.s i * d.1 i + z.x i * d.2.2 i)
  map_add' := by
    rintro ⟨u, w, v⟩ ⟨u', w', v'⟩
    refine Prod.ext ?_ (Prod.ext ?_ (PiLp.ext fun i => ?_))
    · simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
    · exact map_add A u u'
    · change z.s i * (u i + u' i) + z.x i * (v i + v' i) =
        (z.s i * u i + z.x i * v i) + (z.s i * u' i + z.x i * v' i)
      ring
  map_smul' := by
    rintro a ⟨u, w, v⟩
    refine Prod.ext ?_ (Prod.ext ?_ (PiLp.ext fun i => ?_))
    · simp [smul_add]
    · exact map_smul A a u
    · change z.s i * (a * u i) + z.x i * (a * v i) = a * (z.s i * u i + z.x i * v i)
      ring

private theorem lpNewtonMap_injective (hA : Function.Surjective A)
    (hx : ∀ i, 0 < z.x i) (hs : ∀ i, 0 < z.s i) : Function.Injective (lpNewtonMap A z) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨u, w, v⟩ hd
  have hu : A u = 0 := congrArg (fun d => d.2.1) hd
  have hv : A.adjoint w + v = 0 := congrArg Prod.fst hd
  have he (i : ι) : z.s i * u i + z.x i * v i = 0 := congrArg (fun d => d.2.2 i) hd
  have hneg (i : ι) : u i * v i ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (hx i)
    nlinarith only [congrArg (· * u i) (he i), mul_nonneg (hs i).le (sq_nonneg (u i))]
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hneg i)).mp
    (lp_direction_orthogonal hu hv)
  have huv (i : ι) : u i = 0 ∧ v i = 0 := by
    have h := he i
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with h' | h'
    · rw [h', mul_zero, zero_add] at h
      exact ⟨h', (mul_eq_zero.mp h).resolve_left (hx i).ne'⟩
    · rw [h', mul_zero, add_zero] at h
      exact ⟨(mul_eq_zero.mp h).resolve_left (hs i).ne', h'⟩
  have hv0 : v = 0 := PiLp.ext fun i => (huv i).2
  rw [hv0, add_zero] at hv
  refine Prod.ext (PiLp.ext fun i => (huv i).1) (Prod.ext ?_ hv0)
  change w = 0
  apply ext_inner_left ℝ
  intro y
  obtain ⟨x, rfl⟩ := hA y
  rw [← A.adjoint_inner_right, hv, inner_zero_right, inner_zero_right]

/-- Positive primal and slack coordinates give a trivial kernel; surjectivity of `A`
fixes the multiplier. Finite dimensionality then gives a solve for every target `ν`. -/
theorem existsUnique_lpNewtonDirection (hA : Function.Surjective A)
    (hx : ∀ i, 0 < z.x i) (hs : ∀ i, 0 < z.s i) (ν : ℝ) :
    ∃! d, LPNewtonDirection A z ν d := by
  let r : X := WithLp.toLp 2 fun i => ν - z.x i * z.s i
  have hinj := lpNewtonMap_injective hA hx hs
  obtain ⟨⟨u, w, v⟩, hd⟩ := LinearMap.injective_iff_surjective.mp hinj (0, 0, r)
  refine ⟨⟨u, w, v⟩, ⟨congrArg (fun d => d.2.1) hd, congrArg Prod.fst hd,
    fun i => congrArg (fun d => d.2.2 i) hd⟩, ?_⟩
  rintro ⟨u', w', v'⟩ he
  have heq : lpNewtonMap A z (u', w', v') = (0, 0, r) :=
    Prod.ext he.dual (Prod.ext he.primal (PiLp.ext he.linearized))
  obtain ⟨rfl, rfl, rfl⟩ := show u' = u ∧ w' = w ∧ v' = v by
    simpa only [Prod.mk.injEq] using hinj (heq.trans hd.symm)
  rfl

end Optimlib
