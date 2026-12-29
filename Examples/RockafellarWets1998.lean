/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Stability of a quadratic program under perturbation of a bound

An application of Rockafellar and Wets, *Variational Analysis*, Theorems 7.33
and 9.40. The example uses a moving feasible set, not pointwise convergence
of the objectives. It illustrates the perturbation viewpoint of Bonnans and Shapiro.
-/

set_option autoImplicit false

open Set Filter
open scoped Topology

namespace Optimlib.Examples.RockafellarWets1998

open LowerBoundQuadratic

/-- The indicator formulation and the original problem have the same solutions and value. -/
theorem reformulation (p : ℝ) :
    argmin (cost p) = minimizers (fun x : ℝ => x ^ 2) (Ici p) ∧
    (⨅ x, cost p x) = optimalValue (fun x : ℝ => x ^ 2) (Ici p) :=
  ⟨argmin_add_convexIndicator _ _, iInf_add_convexIndicator _ _⟩

theorem branches :
    argmin (cost (-1)) = {0} ∧ (⨅ x, cost (-1) x) = 0 ∧
    argmin (cost 2) = {2} ∧ (⨅ x, cost 2 x) = ((4 : ℝ) : EReal) := by
  norm_num [argmin_eq, value]

theorem stability {p ε u : ℕ → ℝ} {b : ℝ} (hp : Tendsto p atTop (𝓝 b))
    (he : ∀ n, 0 ≤ ε n) (he' : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, p n ≤ u n ∧ (u n) ^ 2 ≤ max (p n) 0 ^ 2 + ε n) :
    Tendsto (fun n => optimalValue (fun x : ℝ => x ^ 2) (Ici (p n))) atTop
        (𝓝 ((max b 0 ^ 2 : ℝ) : EReal)) ∧ Tendsto u atTop (𝓝 (max b 0)) := by
  have hv := ((epiConverges hp).minimization (fun _ => proper _) (fun _ => lsc _)
    (proper b) (lsc b) (levelBounded p)).1
  rw [value] at hv
  refine ⟨?_, tendsto_of_approximate hp he he' hu⟩
  simpa only [fun p => (reformulation p).2] using hv

def response (p : ℝ) : Set ℝ := {max p 0}

theorem response_eq (p : ℝ) : response p = argmin (cost p) := (argmin_eq p).symm

theorem aubin : AubinWithAt response 0 0 1 := by
  refine ⟨by simp [response], zero_le_one, 1, one_pos, fun a a' y _ _ _ hy =>
    ⟨max a' 0, rfl, ?_⟩⟩
  change y = max a 0 at hy
  rw [hy]
  simpa using lipschitz_solution.dist_le_mul a a'

theorem sharp {L : ℝ} (h : AubinWithAt response 0 0 L) : 1 ≤ L := by
  obtain ⟨r, hr, ha⟩ := h.2.2
  have hpos : 0 < r / 2 := half_pos hr
  have hd : dist (r / 2) 0 < r := by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith
  obtain ⟨y, hy, hb⟩ := ha _ 0 _ hd (by simpa) hd (max_eq_left hpos.le).symm
  have h0 : y = 0 := by simpa [response] using hy
  rw [h0, Real.dist_eq, sub_zero, abs_of_pos hpos] at hb
  exact (mul_le_mul_iff_left₀ hpos).mp (by simpa using hb)

/-- At the corner neither classical differentiability nor a smaller constant holds. -/
theorem modulus :
    ¬ DifferentiableAt ℝ (fun p : ℝ => max p 0) 0 ∧
    aubinModulus response 0 0 = 1 ∧ limitingCoderivativeNorm response 0 0 = 1 := by
  have hcl : IsClosed (setValuedGraph response) :=
    isClosed_eq (WithLp.continuous_snd 2 ℝ ℝ)
      (lipschitz_solution.continuous.comp (WithLp.continuous_fst 2 ℝ ℝ))
  have hm := aubinModulus_eq_limitingCoderivativeNorm aubin.1
    (hcl.isLocallyClosed.isLocallyClosedAt aubin.1)
  have he : aubinModulus response 0 0 = 1 := le_antisymm
    (by simpa using aubin.aubinModulus_le)
    (le_iInf₂ fun _ h => ENNReal.one_le_ofReal.mpr (sharp h))
  exact ⟨not_differentiableAt_solution, he, hm.symm.trans he⟩

end Optimlib.Examples.RockafellarWets1998

#print axioms Optimlib.LowerBoundQuadratic.cost
#print axioms Optimlib.LowerBoundQuadratic.cost_le_iff
#print axioms Optimlib.LowerBoundQuadratic.proper
#print axioms Optimlib.LowerBoundQuadratic.solutions
#print axioms Optimlib.LowerBoundQuadratic.argmin_eq
#print axioms Optimlib.LowerBoundQuadratic.value
#print axioms Optimlib.LowerBoundQuadratic.epiConverges
#print axioms Optimlib.LowerBoundQuadratic.lsc
#print axioms Optimlib.LowerBoundQuadratic.levelBounded
#print axioms Optimlib.LowerBoundQuadratic.tendsto_of_approximate
#print axioms Optimlib.LowerBoundQuadratic.lipschitz_solution
#print axioms Optimlib.LowerBoundQuadratic.solution_slopes
#print axioms Optimlib.LowerBoundQuadratic.not_differentiableAt_solution
#print axioms Optimlib.Examples.RockafellarWets1998.reformulation
#print axioms Optimlib.Examples.RockafellarWets1998.branches
#print axioms Optimlib.Examples.RockafellarWets1998.stability
#print axioms Optimlib.Examples.RockafellarWets1998.response
#print axioms Optimlib.Examples.RockafellarWets1998.response_eq
#print axioms Optimlib.Examples.RockafellarWets1998.aubin
#print axioms Optimlib.Examples.RockafellarWets1998.sharp
#print axioms Optimlib.Examples.RockafellarWets1998.modulus
