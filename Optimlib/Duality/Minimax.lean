/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Sion

import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex

/-!
# Finite zero-sum games

The row player minimizes the payment to the column player. Their mixed strategies are
probability vectors. We use Sion's theorem on these compact convex sets, then identify
both values in `EReal` with the real payoff at a saddle point.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Convexity

/-- The simplex of mixed strategies on a finite set of pure actions. -/
def mixedStrategies (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

variable (ι : Type*) [Fintype ι]

private theorem mixedStrategies_eq_range :
    mixedStrategies ι = Set.range (fun t : StdSimplex ℝ ι => (t.weights : ι → ℝ)) := by
  rw [StdSimplex.range_toFun_comp_weights]
  ext
  simp [mixedStrategies]

theorem mixedStrategies_nonempty [Nonempty ι] : (mixedStrategies ι).Nonempty := by
  rw [mixedStrategies_eq_range]
  exact Set.range_nonempty _

theorem isCompact_mixedStrategies : IsCompact (mixedStrategies ι) := by
  rw [mixedStrategies_eq_range]
  exact isCompact_range (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous

theorem convex_mixedStrategies : Convex ℝ (mixedStrategies ι) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i => add_nonneg (mul_nonneg ha (hp.1 i)) (mul_nonneg hb (hq.1 i)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hp.2, hq.2, mul_one, hab]

variable {ι} {κ : Type*} [Fintype κ]

/-- Expected payment from the row player to the column player for a payoff table `A`. -/
noncomputable def mixedPayoff (A : ι → κ → ℝ) (p : ι → ℝ) (q : κ → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * q j * A i j

variable (A : ι → κ → ℝ)

theorem continuous_mixedPayoff : Continuous (Function.uncurry (mixedPayoff A)) := by
  unfold Function.uncurry mixedPayoff
  fun_prop

theorem convexOn_mixedPayoff_left (q : κ → ℝ) :
    ConvexOn ℝ (mixedStrategies ι) (fun p => mixedPayoff A p q) := by
  refine ⟨convex_mixedStrategies ι, fun p _ p' _ a b _ _ _ => le_of_eq ?_⟩
  simp only [mixedPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem concaveOn_mixedPayoff_right (p : ι → ℝ) :
    ConcaveOn ℝ (mixedStrategies κ) (mixedPayoff A p) := by
  refine ⟨convex_mixedStrategies κ, fun q _ q' _ a b _ _ _ => le_of_eq ?_⟩
  simp only [mixedPayoff, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, add_mul,
    mul_assoc, mul_left_comm, Finset.sum_add_distrib, Finset.mul_sum]

/-- Every finite zero-sum game with nonempty action sets has a mixed saddle point. -/
theorem exists_saddlePoint_mixedPayoff [Nonempty ι] [Nonempty κ] :
    ∃ p ∈ mixedStrategies ι, ∃ q ∈ mixedStrategies κ,
      IsSaddlePointOn (mixedStrategies ι) (mixedStrategies κ) (mixedPayoff A) p q := by
  have h := continuous_mixedPayoff A
  exact Sion.exists_isSaddlePointOn
    (mixedStrategies_nonempty ι) (convex_mixedStrategies ι) (isCompact_mixedStrategies ι)
    (fun q _ => (h.uncurry_right q).continuousOn.lowerSemicontinuousOn)
    (fun q _ => (convexOn_mixedPayoff_left A q).quasiconvexOn)
    (convex_mixedStrategies κ) (mixedStrategies_nonempty κ) (isCompact_mixedStrategies κ)
    (fun p _ => (h.uncurry_left p).continuousOn.upperSemicontinuousOn)
    (fun p _ => (concaveOn_mixedPayoff_right A p).quasiconcaveOn)

/-- Both game values equal the finite payoff at any feasible saddle point. -/
theorem mixedPayoff_saddle_value {p : ι → ℝ} {q : κ → ℝ}
    (hp : p ∈ mixedStrategies ι) (hq : q ∈ mixedStrategies κ)
    (h : IsSaddlePointOn (mixedStrategies ι) (mixedStrategies κ) (mixedPayoff A) p q) :
    (⨅ x ∈ mixedStrategies ι, ⨆ y ∈ mixedStrategies κ, (mixedPayoff A x y : EReal)) =
      mixedPayoff A p q ∧
    (⨆ y ∈ mixedStrategies κ, ⨅ x ∈ mixedStrategies ι, (mixedPayoff A x y : EReal)) =
      mixedPayoff A p q :=
  isSaddlePointOn_value (f := fun x y => (mixedPayoff A x y : EReal)) hp hq
    fun x hx y hy => EReal.coe_le_coe (h x hx y hy)

/-- Von Neumann's minimax equality for finite zero-sum games. -/
theorem mixedPayoff_minimax [Nonempty ι] [Nonempty κ] :
    (⨅ p ∈ mixedStrategies ι, ⨆ q ∈ mixedStrategies κ, (mixedPayoff A p q : EReal)) =
      ⨆ q ∈ mixedStrategies κ, ⨅ p ∈ mixedStrategies ι, (mixedPayoff A p q : EReal) := by
  obtain ⟨p, hp, q, hq, h⟩ := exists_saddlePoint_mixedPayoff A
  obtain ⟨hmin, hmax⟩ := mixedPayoff_saddle_value A hp hq h
  exact hmin.trans hmax.symm

end Optimlib
