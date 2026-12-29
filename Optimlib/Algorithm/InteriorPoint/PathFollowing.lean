/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Algorithm.InteriorPoint.ConicBarrier
public import Optimlib.Analysis.Convergence
public import Optimlib.Algorithm.SelfConcordantNewton

/-!
# One Newton correction per barrier weight

The initial point is strictly feasible and has decrement at most 1/8. We
increase the weight *before* solving the Newton system. A certificate for the
last point uses one additional solve there, not a further primal update.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def pathFactor (ν : ℝ) : ℝ := 1 + 1 / (10 * Real.sqrt ν)

def pathWeight (ν t : ℝ) (k : ℕ) : ℝ := pathFactor ν ^ k * t

def pathPoint (A : E →L[ℝ] F) (c : E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (ν t : ℝ) (x : E) : ℕ → E
  | 0 => x
  | k + 1 =>
    let z := pathPoint A c φ H ν t x k
    z + (pathPair A c φ H (pathWeight ν t (k + 1)) z).1

def pathGap (A : E →L[ℝ] F) (b : F) (c : E) (φ : E → ℝ) (H : E → E →L[ℝ] E)
    (ν t : ℝ) (x : E) (k : ℕ) : ℝ :=
  let z := pathPoint A c φ H ν t x k
  ⟪c, z⟫ - ⟪b, pathDual A c φ H (pathWeight ν t k) z⟫

/-- The feasibility and decrement invariant. -/
structure PathNear (K : ProperCone ℝ E) (A : E →L[ℝ] F) (b : F) (c : E)
    (φ : E → ℝ) (H : E → E →L[ℝ] E) (t : ℝ) (x : E) : Prop where
  weight : 0 < t
  mem : x ∈ interior (K : Set E)
  eq : A x = b
  small : pathDecrement A c φ H t x ≤ 1 / 8

/-- Number of weight increases sufficient for tolerance ε. -/
def pathCount (ν t ε : ℝ) : ℕ :=
  ⌈max 0 (Real.log (9 * ν / (8 * t) / ε) / Real.log (pathFactor ν))⌉₊

/-- A simpler count with explicit square-root dependence on the barrier parameter. -/
def pathSqrtCount (ν t ε : ℝ) : ℕ :=
  ⌈11 * Real.sqrt ν * max 0 (Real.log (9 * ν / (8 * t) / ε))⌉₊

variable {ν t ε : ℝ}

theorem one_lt_pathFactor (hν : 1 ≤ ν) : 1 < pathFactor ν := by
  have hv : 0 < ν := zero_lt_one.trans_le hν
  unfold pathFactor
  exact lt_add_of_pos_right _ (by positivity)

theorem pathWeight_succ (ν t : ℝ) (k : ℕ) :
    pathWeight ν t (k + 1) = pathFactor ν * pathWeight ν t k := by
  rw [pathWeight, pathWeight, pow_succ', mul_assoc]

theorem pathCount_le_sqrtCount (hν : 1 ≤ ν) :
    pathCount ν t ε ≤ pathSqrtCount ν t ε := by
  have hs : 1 ≤ Real.sqrt ν := Real.one_le_sqrt.mpr hν
  have hp : 0 < Real.sqrt ν := zero_lt_one.trans_le hs
  have hf := one_lt_pathFactor hν
  have hlog := Real.log_pos hf
  have hbound : 1 ≤ 11 * Real.sqrt ν * Real.log (pathFactor ν) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr (zero_lt_one.trans hf))
    rw [Real.log_inv] at h
    have hr : 1 - (pathFactor ν)⁻¹ = 1 / (10 * Real.sqrt ν + 1) := by
      unfold pathFactor
      field_simp
      ring
    have hlow : 1 / (10 * Real.sqrt ν + 1) ≤ Real.log (pathFactor ν) := by linarith
    have hprod := (div_le_iff₀ (by positivity : 0 < 10 * Real.sqrt ν + 1)).mp hlow
    nlinarith [mul_le_mul_of_nonneg_right hs hlog.le]
  apply Nat.ceil_mono
  refine max_le (by positivity) ?_
  rw [div_le_iff₀ hlog, mul_right_comm]
  exact (le_max_right _ _).trans (le_mul_of_one_le_left (le_max_left _ _) hbound)

namespace ConicBarrier

variable {K : ProperCone ℝ E} {φ : E → ℝ} {H : E → E →L[ℝ] E}
  {A : E →L[ℝ] F} {b : F} {c x : E} (h : ConicBarrier K φ H ν)

include h

/-- The weight increase alone raises the decrement by at most this amount. -/
theorem shift_bound (hA : Function.Surjective A) (hx : x ∈ interior (K : Set E))
    (c : E) (t : ℝ) :
    pathDecrement A c φ H (pathFactor ν * t) x ≤
      pathFactor ν * pathDecrement A c φ H t x + 1 / (10 * Real.sqrt ν) * Real.sqrt ν := by
  let d := (pathPair A c φ H (pathFactor ν * t) x).1
  let u := (pathPair A c φ H t x).1
  have hd := h.pair_spec hA hx c (pathFactor ν * t)
  have hu := h.pair_spec hA hx c t
  have hf := one_lt_pathFactor h.one_le
  have hδ : 0 ≤ pathFactor ν - 1 := sub_nonneg.mpr hf.le
  have hcomb : ⟪H x d, d⟫ = pathFactor ν * ⟪H x u, d⟫ +
      (pathFactor ν - 1) * ⟪gradient φ x, d⟫ := by
    have h1 : ⟪(pathFactor ν * t) • c + gradient φ x, d⟫ = -⟪H x d, d⟫ := hd.inner_eq
    have h2 : ⟪t • c + gradient φ x, d⟫ = -⟪H x u, d⟫ := hu.inner_eq_of_tangent hd.tangent
    rw [inner_add_left, real_inner_smul_left] at h1 h2
    linear_combination h1 - pathFactor ν * h2
  have hcs := (le_abs_self _).trans (h.hessian.cauchy_schwarz hx u d)
  have hb := (le_abs_self _).trans (h.gradient_bound hx d)
  have hsq : localNorm (H x) d ^ 2 ≤
      (pathFactor ν * localNorm (H x) u + (pathFactor ν - 1) * Real.sqrt ν) *
        localNorm (H x) d := by
    rw [h.hessian.localNorm_sq hx, hcomb, add_mul, mul_assoc, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left hcs (zero_le_one.trans hf.le))
      (mul_le_mul_of_nonneg_left hb hδ)
  change localNorm (H x) d ≤ pathFactor ν * localNorm (H x) u + _
  rw [show 1 / (10 * Real.sqrt ν) = pathFactor ν - 1 by unfold pathFactor; ring]
  by_cases hd0 : d = 0
  · rw [hd0, localNorm_zero]
    exact add_nonneg (mul_nonneg (zero_le_one.trans hf.le) (localNorm_nonneg _ _))
      (mul_nonneg hδ (Real.sqrt_nonneg _))
  rw [sq] at hsq
  exact le_of_mul_le_mul_right hsq (h.pos.localNorm_pos hx hd0)

theorem shifted_decrement (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) :
    pathDecrement A c φ H (pathFactor ν * t) x ≤ 19 / 80 := by
  have hs : 1 ≤ Real.sqrt ν := Real.one_le_sqrt.mpr h.one_le
  have hp : 0 < Real.sqrt ν := zero_lt_one.trans_le hs
  have hd : 1 / (10 * Real.sqrt ν) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have he : 1 / (10 * Real.sqrt ν) * Real.sqrt ν = 1 / 10 := by field_simp
  refine (h.shift_bound hA hx.mem c t).trans ?_
  rw [he]
  have hmul := mul_le_mul_of_nonneg_left hx.small
    (zero_le_one.trans (one_lt_pathFactor h.one_le).le)
  unfold pathFactor at *
  linarith

/-- The new weight is used for the solve at the old point as well as for
the certificate at the new point. -/
theorem step (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) :
    let s := pathFactor ν * t
    let y := x + (pathPair A c φ H s x).1
    PathNear K A b c φ H s y ∧ pathDecrement A c φ H s y ≤ 1 / 9 := by
  intro s y
  have hs : 0 < s := mul_pos (zero_lt_one.trans (one_lt_pathFactor h.one_le)) hx.weight
  let p := pathPair A c φ H s x
  let Fₛ := fun z => ⟪s • c, z⟫ + φ z
  have hd : EqualityNewtonDirection A (H x) (gradient Fₛ x) p.1 p.2 := by
    rw [show gradient Fₛ x = _ from h.hessian.gradient_add_linear hx.mem (s • c)]
    exact h.pair_spec hA hx.mem c s
  have hl : localNorm (H x) p.1 ≤ 1 / 4 :=
    (h.shifted_decrement hA hx).trans (by norm_num)
  obtain ⟨hy, z, hz, he⟩ := (h.hessian.add_linear (s • c)).exists_next_of_quarter
    h.mixed h.pos h.dikin hA hx.mem hd hl
  have hme : y ∈ interior (K : Set E) := hy
  rw [h.hessian.gradient_add_linear hy] at hz
  have hdec : pathDecrement A c φ H s y ≤ 1 / 9 := by
    rw [pathDecrement, h.pair_eq hA hme hz]
    exact he
  have heq : A y = b := by
    change A (x + p.1) = b
    rw [map_add, hd.tangent, add_zero, hx.eq]
  exact ⟨⟨hs, hme, heq, hdec.trans (by norm_num)⟩, hdec⟩

theorem iterate_near (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) (k : ℕ) :
    PathNear K A b c φ H (pathWeight ν t k) (pathPoint A c φ H ν t x k) := by
  induction k with
  | zero => simpa [pathWeight, pathPoint] using hx
  | succ k ih =>
    rw [pathPoint, pathWeight_succ]
    exact (h.step hA ih).1

theorem iterate_dual (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) (k : ℕ) :
    pathDual A c φ H (pathWeight ν t k) (pathPoint A c φ H ν t x k) ∈
      conicDualFeasible K A c := by
  have hy := h.iterate_near hA hx k
  exact h.dual_feasible hA hy.mem hy.weight (hy.small.trans (by norm_num))

theorem iterate_gap (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) (k : ℕ) :
    0 ≤ pathGap A b c φ H ν t x k ∧
      pathGap A b c φ H ν t x k ≤ (pathFactor ν)⁻¹ ^ k * (9 * ν / (8 * t)) := by
  have hy := h.iterate_near hA hx k
  obtain ⟨hl, hu⟩ := h.gap_bounds hA hy.mem hy.eq hy.weight (hy.small.trans (by norm_num))
  refine ⟨hl, hu.trans ?_⟩
  have hv := h.one_le
  have hsq : Real.sqrt ν ≤ ν := by
    nlinarith [Real.one_le_sqrt.mpr hv, Real.sq_sqrt (zero_le_one.trans hv)]
  have hbound := (mul_le_mul_of_nonneg_left hy.small (Real.sqrt_nonneg ν)).trans
    (mul_le_mul_of_nonneg_right hsq (by norm_num))
  rw [show (pathFactor ν)⁻¹ ^ k * (9 * ν / (8 * t)) =
      (9 * ν / 8) / pathWeight ν t k by rw [inv_pow, pathWeight]; ring]
  exact div_le_div_of_nonneg_right (by linarith only [hbound]) hy.weight.le

theorem tendsto_gap (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x) :
    Tendsto (pathGap A b c φ H ν t x) atTop (𝓝 0) := by
  have hf := one_lt_pathFactor h.one_le
  exact tendsto_zero_of_le_geometric (inv_nonneg.mpr (zero_le_one.trans hf.le))
    (inv_lt_one_of_one_lt₀ hf) (fun k => (h.iterate_gap hA hx k).1)
    (fun k => (h.iterate_gap hA hx k).2)

/-- No optimizer or pre-existing infinite trajectory is assumed. -/
theorem gap_le_epsilon (hA : Function.Surjective A) (hx : PathNear K A b c φ H t x)
    (hε : 0 < ε) {k : ℕ} (hk : pathCount ν t ε ≤ k) :
    pathGap A b c φ H ν t x k ≤ ε := by
  have hf := one_lt_pathFactor h.one_le
  have ht := hx.weight
  have hv := zero_lt_one.trans_le h.one_le
  refine le_epsilon_of_le_geometric (inv_pos.mpr (zero_lt_one.trans hf))
    (inv_lt_one_of_one_lt₀ hf) (by positivity) hε (h.iterate_gap hA hx k).2 ?_
  rw [← inv_div (9 * ν / (8 * t)) ε, Real.log_inv, Real.log_inv, neg_div_neg_eq]
  exact (le_max_right _ _).trans (Nat.ceil_le.mp hk)

end ConicBarrier

end

end Optimlib
