/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.Incidence
public import Optimlib.Problem.IntegerHull

/-!
# Minimum-cost integral flows

The capacitated net-inflow system has an integral feasible polyhedron.
Consequently real feasibility suffices for an integer optimum for any real
linear objective. Feasibility itself implies nonnegative capacities.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

open Matrix IntegerPolyhedron

variable {V E : Type*} [DecidableEq V] [Fintype E] (tail head : E → V)
  (d : V → ℤ) (u : E → ℤ)

/-- Stack the two signs of the balance constraint above the capacity rows.
Nonnegativity is part of `P`. -/
theorem flowFeasible_eq_P [DecidableEq E] :
    flowFeasible tail head d u =
      P (((incidence tail head).fromRows (-incidence tail head)).fromRows 1)
        (Sum.elim (Sum.elim d (-d)) u) := by
  ext x
  rw [mem_flowFeasible_iff, mem_P_iff, fromRows_mulVec_le_integerPoint_iff,
    fromRows_mulVec_le_integerPoint_iff]
  have hneg : integerPoint (-d) = -integerPoint d := by ext; simp [integerPoint]
  rw [hneg, Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mulVec, Matrix.neg_mulVec, neg_le_neg_iff, ← le_antisymm_iff]
  tauto

variable [Fintype V]

theorem integral_flowFeasible : Integral (flowFeasible tail head d u) := by
  classical
  rw [flowFeasible_eq_P]
  exact (hoffmanKruskal _).mp (tu_fromRows_neg (incidence_tu tail head)).fromRows_one _

theorem isCompact_flowFeasible : IsCompact (flowFeasible tail head d u) := by
  classical
  have hs : IsClosed (flowFeasible tail head d u) := by
    rw [flowFeasible_eq_P]
    exact (isPolyhedralSet_P _ _).isClosed
  have hc : IsCompact (Set.Icc (0 : E → ℝ) (integerPoint u)) := isCompact_Icc
  exact (hc.image (PiLp.continuous_toLp 2 (fun _ : E => ℝ))).of_isClosed_subset hs
    fun x hx => ⟨x.ofLp, ⟨hx.2.1, hx.2.2⟩, rfl⟩

/-- Real feasibility implies integer attainment, without any integrality
assumption on the cost. -/
theorem exists_integral_flow_minimizer (c : EuclideanSpace ℝ E)
    (hne : (flowFeasible tail head d u).Nonempty) :
    ∃ z ∈ Z (flowFeasible tail head d u),
      ι z ∈ minimizers (fun x => ⟪c, x⟫) (flowFeasible tail head d u) :=
  exists_integer_minimizer_of_integral_of_isCompact (integral_flowFeasible tail head d u)
    (isCompact_flowFeasible tail head d u) hne c

end Optimlib
