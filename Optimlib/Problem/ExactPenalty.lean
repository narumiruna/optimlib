/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.LinearProgram
public import Optimlib.Problem.QuadraticProgram
public import Optimlib.Variational.Hoffman

/-!
# Hoffman bounds for linear and quadratic programs and exact penalties

Packing the affine rows gives a feasibility bound for either model. Adding a linear
cost row also bounds distance to the optimal face of an LP. For a Lipschitz cost,
repairing a violation proves exactness without assuming that either infimum is attained.
-/

@[expose] public section

set_option autoImplicit false

open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {X ι κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-! ## Feasible sets -/

/-- The continuous linear map whose coordinates pair the input with the specified rows. -/
noncomputable def Mixed.innerRows (a : ι → X) : X →L[ℝ] EuclideanSpace ℝ ι :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => innerSL ℝ (a i))

/-- Coordinate evaluation of the packed rows. -/
theorem Mixed.innerRows_apply (a : ι → X) (x : X) (i : ι) :
    innerRows a x i = ⟪a i, x⟫ := rfl

/-- QP inequalities and equalities are exactly the two blocks of a mixed polyhedron. -/
theorem qpFeasible_eq_polyhedron (a : ι → X) (b : ι → ℝ) (d : κ → X) (e : κ → ℝ) :
    qpFeasible a b d e = Mixed.polyhedron (Mixed.innerRows a) (WithLp.toLp 2 b)
      (Mixed.innerRows d) (WithLp.toLp 2 e) := by
  ext x
  rw [mem_qpFeasible_iff, Mixed.polyhedron, Set.mem_ofPred_eq, PiLp.ext_iff]
  rfl

/-- A single feasibility bound works for all consistent QP right-hand sides. -/
theorem exists_qp_hoffman [Fintype ι] [Fintype κ] [FiniteDimensional ℝ X]
    (a : ι → X) (d : κ → X) :
    ∃ H : ℝ, 0 < H ∧ ∀ b e, (qpFeasible a b d e).Nonempty → ∀ x,
      ∃ p ∈ qpFeasible a b d e, ‖x - p‖ ≤ H * Mixed.violation (Mixed.innerRows a)
        (WithLp.toLp 2 b) (Mixed.innerRows d) (WithLp.toLp 2 e) x := by
  obtain ⟨H, hH, h⟩ := Mixed.exists_hoffman (Mixed.innerRows a) (Mixed.innerRows d)
  refine ⟨H, hH, fun b e => ?_⟩
  rw [qpFeasible_eq_polyhedron]
  exact h _ _

section LP

local notation "E" => EuclideanSpace ℝ ι

/-- Nonnegativity in standard form is the block `-I x ≤ 0`. -/
theorem lpFeasible_eq_polyhedron [Fintype ι] [Fintype τ] (A : E →L[ℝ] EuclideanSpace ℝ τ)
    (b : EuclideanSpace ℝ τ) :
    lpFeasible A b = Mixed.polyhedron (-(ContinuousLinearMap.id ℝ E)) 0 A b := by
  ext x
  rw [mem_lpFeasible_iff]
  change A x = b ∧ 0 ≤ x ↔ -x ≤ 0 ∧ A x = b
  rw [neg_nonpos, and_comm]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Changing the orthonormal coordinates of the equality block preserves feasibility. -/
theorem lpFeasible_comp_isometry [Fintype τ] (e : Y ≃ₗᵢ[ℝ] EuclideanSpace ℝ τ)
    (A : E →L[ℝ] Y) (b : Y) :
    lpFeasible (e.toLinearIsometry.toContinuousLinearMap.comp A) (e b) = lpFeasible A b := by
  ext x
  rw [mem_lpFeasible_iff, mem_lpFeasible_iff]
  exact and_congr_left' e.injective.eq_iff

variable [Fintype ι] [FiniteDimensional ℝ Y]

/-- The standard LP feasibility bound uses the negative part of `x` and the equality residual. -/
theorem exists_lp_hoffman (A : E →L[ℝ] Y) :
    ∃ H : ℝ, 0 < H ∧ ∀ b, (lpFeasible A b).Nonempty → ∀ x,
      ∃ p ∈ lpFeasible A b, ‖x - p‖ ≤ H * (‖(-x)⁺‖ + ‖A x - b‖) := by
  let e := (stdOrthonormalBasis ℝ Y).repr
  let C := e.toLinearIsometry.toContinuousLinearMap.comp A
  obtain ⟨H, hH, h⟩ := Mixed.exists_hoffman (-(ContinuousLinearMap.id ℝ E)) C
  refine ⟨H, hH, fun b hne x => ?_⟩
  rw [← lpFeasible_comp_isometry e, lpFeasible_eq_polyhedron] at hne ⊢
  obtain ⟨p, hp, hle⟩ := h 0 (e b) hne x
  refine ⟨p, hp, ?_⟩
  change ‖x - p‖ ≤ H * (‖(-x - 0)⁺‖ + ‖e (A x) - e b‖) at hle
  rwa [sub_zero, ← map_sub, e.norm_map] at hle

/-! ## The optimal face of a linear program -/

/-- Add a cost row at `none` to the nonnegativity rows at `some i`. -/
noncomputable def lpCostRows (c : E) : E →L[ℝ] EuclideanSpace ℝ (Option ι) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Option ι => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => i.elim (innerSL ℝ c) (fun j => -EuclideanSpace.proj j))

/-- The upper bound is `p` on the cost row and zero on all other rows. -/
noncomputable def lpCostBound (ι : Type*) (p : ℝ) : EuclideanSpace ℝ (Option ι) :=
  WithLp.toLp 2 (fun i : Option ι => i.elim p (fun _ => 0))

variable [Fintype τ] {C : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ τ}
  {b : EuclideanSpace ℝ τ} {c x : EuclideanSpace ℝ ι} {p : ℝ}

/-- For a finite LP optimum `p`, the extra inequality `⟪c,x⟫ ≤ p` cuts out the optimal face. -/
theorem lp_minimizers_eq_polyhedron
    (hp : optimalValue (fun y => ⟪c, y⟫) (lpFeasible C b) = p) :
    minimizers (fun y => ⟪c, y⟫) (lpFeasible C b) =
      Mixed.polyhedron (lpCostRows c) (lpCostBound ι p) C b := by
  ext y
  rw [mem_minimizers_iff_optimalValue, mem_lpFeasible_iff, hp, EReal.coe_eq_coe_iff]
  change _ ↔ (∀ i, lpCostRows c y i ≤ lpCostBound ι p i) ∧ C y = b
  rw [Option.forall]
  change _ ↔ (⟪c, y⟫ ≤ p ∧ ∀ i, -y i ≤ 0) ∧ C y = b
  simp only [neg_nonpos]
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨⟨le_rfl, hy.2⟩, hy.1⟩
  · rintro ⟨⟨hle, hpos⟩, he⟩
    have hy : y ∈ lpFeasible C b := mem_lpFeasible_iff.mpr ⟨he, hpos⟩
    exact ⟨⟨he, hpos⟩, le_antisymm (EReal.coe_le_coe_iff.mp (le_optimalValue_iff.mp hp.ge y hy)) hle⟩

/-- At a feasible point only the cost row can be violated, by exactly the objective gap. -/
theorem violation_lpCostRows (hx : x ∈ lpFeasible C b) (hgap : p ≤ ⟪c, x⟫) :
    Mixed.violation (lpCostRows c) (lpCostBound ι p) C b x = ⟪c, x⟫ - p := by
  rw [mem_lpFeasible_iff] at hx
  rw [Mixed.violation, hx.1, sub_self, norm_zero, add_zero,
    ← sq_eq_sq₀ (norm_nonneg _) (sub_nonneg.mpr hgap), Mixed.norm_posPart_sq, Fintype.sum_option]
  change max (⟪c, x⟫ - p) 0 ^ 2 + ∑ i, max (-x i - 0) 0 ^ 2 = _
  have h (i : ι) : max (-x i) 0 = 0 := max_eq_right (neg_nonpos.mpr (hx.2 i))
  simp [h, max_eq_left (sub_nonneg.mpr hgap)]

/-- The augmented rows give one constant independent of both the right-hand side and
its finite optimal value. The bound includes an actual optimizer, not just an infimum. -/
theorem exists_lp_gap_bound (A : E →L[ℝ] Y) (c : E) :
    ∃ H : ℝ, 0 < H ∧ ∀ (b : Y) (p : ℝ), optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = p →
      (minimizers (fun x => ⟪c, x⟫) (lpFeasible A b)).Nonempty ∧
      ∀ x ∈ lpFeasible A b, ∃ y ∈ minimizers (fun z => ⟪c, z⟫) (lpFeasible A b),
        ‖x - y‖ ≤ H * (⟪c, x⟫ - p) := by
  let e := (stdOrthonormalBasis ℝ Y).repr
  let C := e.toLinearIsometry.toContinuousLinearMap.comp A
  obtain ⟨H, hH, h⟩ := Mixed.exists_hoffman (lpCostRows c) C
  refine ⟨H, hH, fun b p hp => ?_⟩
  rw [← lpFeasible_comp_isometry e] at hp ⊢
  have hne : (lpFeasible C (e b)).Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, optimalValue_empty] at hp
    exact EReal.coe_ne_top p hp.symm
  have hl (x) (hx : x ∈ lpFeasible C (e b)) : p ≤ ⟪c, x⟫ :=
    EReal.coe_le_coe_iff.mp (le_optimalValue_iff.mp hp.ge x hx)
  have hb : BddBelow ((fun x => ⟪c, x⟫) '' lpFeasible C (e b)) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hl x hx
  have hm := lp_minimizers_nonempty hne hb
  refine ⟨hm, fun x hx => ?_⟩
  rw [lp_minimizers_eq_polyhedron hp] at hm ⊢
  rw [← violation_lpCostRows hx (hl x hx)]
  exact h _ _ hm x

/-- Distance from a feasible LP point to the nonempty optimal face is at most a
constant times its objective gap. -/
theorem exists_lp_infDist_le_gap (A : E →L[ℝ] Y) (c : E) :
    ∃ H : ℝ, 0 < H ∧ ∀ (b : Y) (p : ℝ), optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = p →
      ∀ x ∈ lpFeasible A b, Metric.infDist x (minimizers (fun z => ⟪c, z⟫) (lpFeasible A b)) ≤
        H * (⟪c, x⟫ - p) := by
  obtain ⟨H, hH, h⟩ := exists_lp_gap_bound A c
  refine ⟨H, hH, fun b p hp x hx => ?_⟩
  obtain ⟨y, hy, hle⟩ := (h b p hp).2 x hx
  exact (Metric.infDist_le_dist_of_mem hy).trans (by rwa [dist_eq_norm])

end LP

/-! ## Exact penalties -/

namespace Mixed

variable [Fintype κ] [Fintype τ]

/-- The unconstrained cost adds the weighted norm of the violations of the mixed system. -/
noncomputable def penaltyObjective (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) (f : X → ℝ) (r : ℝ) (x : X) : ℝ :=
  f x + r * violation B d A b x

variable {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}
  {L : ℝ≥0} {f : X → ℝ} {H r : ℝ} {x : X}

/-- The penalty vanishes at every feasible point, regardless of the weight. -/
theorem penaltyObjective_of_mem (hx : x ∈ polyhedron B d A b) :
    penaltyObjective B d A b f r x = f x := by
  rw [penaltyObjective, violation_eq_zero_iff.mpr hx, mul_zero, add_zero]

section Repair

variable (hf : LipschitzWith L f)
  (hH : ∀ x, ∃ p ∈ polyhedron B d A b, ‖x - p‖ ≤ H * violation B d A b x)

include hf hH

/-- A Hoffman witness is feasible and moving to it costs at most `L H` times the
violation. The estimate also holds at and below the exact penalty threshold. -/
theorem exists_penalty_repair (r : ℝ) (x : X) :
    ∃ p ∈ polyhedron B d A b, f p + (r - L * H) * violation B d A b x ≤
      penaltyObjective B d A b f r x := by
  obtain ⟨p, hp, hle⟩ := hH x
  have h := hf.norm_sub_le p x
  rw [Real.norm_eq_abs, norm_sub_rev p] at h
  have hdiff := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left hle L.coe_nonneg))
  refine ⟨p, hp, ?_⟩
  unfold penaltyObjective
  linarith only [hdiff]

/-- At the threshold or above, every penalized point can be repaired without increasing cost. -/
theorem exists_feasible_le_penalty (hr : L * H ≤ r) (x : X) :
    ∃ p ∈ polyhedron B d A b, f p ≤ penaltyObjective B d A b f r x := by
  obtain ⟨p, hp, h⟩ := exists_penalty_repair hf hH r x
  exact ⟨p, hp, (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr hr) (violation_nonneg B d A b x))).trans h⟩

/-- The extended optimal values agree even at the threshold, with no attainment hypothesis. -/
theorem optimalValue_penalty (hr : L * H ≤ r) :
    optimalValue (penaltyObjective B d A b f r) Set.univ = optimalValue f (polyhedron B d A b) := by
  refine le_antisymm (le_optimalValue_iff.mpr fun x hx => ?_)
    (le_optimalValue_iff.mpr fun x _ => ?_)
  · rw [← penaltyObjective_of_mem (f := f) (r := r) hx]
    exact optimalValue_le _ (Set.mem_univ x)
  · obtain ⟨p, hp, h⟩ := exists_feasible_le_penalty hf hH hr x
    exact (optimalValue_le f hp).trans (EReal.coe_le_coe h)

/-- Strictly above the threshold, no infeasible point can minimize the penalty. -/
theorem minimizers_penalty (hr : L * H < r) :
    minimizers (penaltyObjective B d A b f r) Set.univ = minimizers f (polyhedron B d A b) := by
  ext x
  rw [mem_minimizers_iff_optimalValue, optimalValue_penalty hf hH hr.le,
    mem_minimizers_iff_optimalValue, and_iff_right (Set.mem_univ x)]
  constructor
  · intro he
    obtain ⟨p, hp, h⟩ := exists_penalty_repair hf hH r x
    have hle : penaltyObjective B d A b f r x ≤ f p :=
      EReal.coe_le_coe_iff.mp (he.ge.trans (optimalValue_le f hp))
    have hz := nonpos_of_mul_nonpos_right ((add_le_iff_nonpos_right _).mp (h.trans hle))
      (sub_pos.mpr hr)
    have hx := violation_eq_zero_iff.mp (le_antisymm hz (violation_nonneg B d A b x))
    exact ⟨hx, by rwa [penaltyObjective_of_mem hx] at he⟩
  · rintro ⟨hx, he⟩
    rwa [penaltyObjective_of_mem hx]

/-- A point within tolerance of the penalized infimum yields a feasible point of no
higher cost within the same tolerance of the constrained infimum. -/
theorem exists_feasible_of_penalty_le (hr : L * H ≤ r) {ε : ℝ}
    (hx : (penaltyObjective B d A b f r x : EReal) ≤
      optimalValue (penaltyObjective B d A b f r) Set.univ + ε) :
    ∃ p ∈ polyhedron B d A b, f p ≤ penaltyObjective B d A b f r x ∧
      (f p : EReal) ≤ optimalValue f (polyhedron B d A b) + ε := by
  obtain ⟨p, hp, h⟩ := exists_feasible_le_penalty hf hH hr x
  rw [optimalValue_penalty hf hH hr] at hx
  exact ⟨p, hp, h, (EReal.coe_le_coe h).trans hx⟩

end Repair

/-- The same Hoffman constant gives exact penalties for every consistent right-hand
side and every globally Lipschitz objective. -/
theorem exists_exactPenalty [FiniteDimensional ℝ X]
    (B : X →L[ℝ] EuclideanSpace ℝ κ) (A : X →L[ℝ] EuclideanSpace ℝ τ) :
    ∃ H : ℝ, 0 < H ∧ ∀ d b, (polyhedron B d A b).Nonempty →
      ∀ {L : ℝ≥0} {f : X → ℝ}, LipschitzWith L f → ∀ r : ℝ, L * H < r →
        optimalValue (penaltyObjective B d A b f r) Set.univ = optimalValue f (polyhedron B d A b) ∧
        minimizers (penaltyObjective B d A b f r) Set.univ = minimizers f (polyhedron B d A b) := by
  obtain ⟨H, hH, h⟩ := exists_hoffman B A
  refine ⟨H, hH, fun d b hne {_ _} hf r hr => ?_⟩
  exact ⟨optimalValue_penalty hf (h d b hne) hr.le, minimizers_penalty hf (h d b hne) hr⟩

end Mixed

end Optimlib
