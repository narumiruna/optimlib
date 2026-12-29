/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Douglas–Rachford can drift for two disjoint parallel lines
-/

set_option autoImplicit false

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ParallelLines

local notation "E" => WithLp 2 (ℝ × ℝ)

def line (c : ℝ) : Set E := {x | x.snd = c}

noncomputable def project (c : ℝ) := prox (convexIndicator (line c)) 1

theorem project_eq (c : ℝ) (x : E) : project c x = WithLp.toLp 2 (x.fst, c) := by
  have hne : (line c).Nonempty := ⟨WithLp.toLp 2 (0, c), rfl⟩
  have hc : Convex ℝ (line c) := by
    intro u hu v hv a b _ _ hab
    change u.snd = c at hu
    change v.snd = c at hv
    change a * u.snd + b * v.snd = c
    rw [hu, hv, ← add_mul, hab, one_mul]
  have hcl : IsClosed (line c) := isClosed_eq (by fun_prop) continuous_const
  rw [project, prox_convexIndicator_eq_iff hne hcl hc one_pos,
    mem_minimizers_halfSquaredDist_iff hc]
  refine ⟨rfl, fun w hw => ?_⟩
  change w.snd = c at hw
  simp [WithLp.prod_inner_apply, hw]

noncomputable def step := douglasRachford (project 0) (project 1)

theorem step_snd (x : E) : (step x).snd = x.snd + 1 := by
  simp [step, douglasRachford, project_eq]

theorem orbit (x : E) (n : ℕ) : (step^[n] x).snd = x.snd + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', step_snd, ih, Nat.cast_succ, add_assoc]

theorem disjoint_drift (x : E) : Disjoint (line 0) (line 1) ∧ (∀ p, step p ≠ p) ∧
    Tendsto (fun n => (step^[n] x).snd) atTop atTop := by
  refine ⟨Set.disjoint_left.mpr ?_, fun p hp => ?_, ?_⟩
  · intro p hp hq
    exact zero_ne_one ((show p.snd = 0 from hp).symm.trans hq)
  · have h := step_snd p
    rw [hp] at h
    linarith
  · simp_rw [orbit]
    exact tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop

end Optimlib.Examples.ParallelLines

#print axioms Optimlib.isFirmlyNonexpansive_coneProjection
#print axioms Optimlib.isFirmlyNonexpansive_prox
#print axioms Optimlib.douglasRachford_eq_average
#print axioms Optimlib.isAveraged_douglasRachford
#print axioms Optimlib.douglasRachford_residual_sq_le
#print axioms Optimlib.exists_tendsto_douglasRachford
#print axioms Optimlib.douglasRachford_tendsto_of_zero_mem_add
#print axioms Optimlib.IsMaximalMonotoneGraph.douglasRachford_tendsto
#print axioms Optimlib.douglasRachford_prox_tendsto
#print axioms Optimlib.douglasRachford_prox_tendsto_of_isMinOn
#print axioms Optimlib.Examples.ParallelLines.line
#print axioms Optimlib.Examples.ParallelLines.project
#print axioms Optimlib.Examples.ParallelLines.step
#print axioms Optimlib.Examples.ParallelLines.project_eq
#print axioms Optimlib.Examples.ParallelLines.step_snd
#print axioms Optimlib.Examples.ParallelLines.orbit
#print axioms Optimlib.Examples.ParallelLines.disjoint_drift
