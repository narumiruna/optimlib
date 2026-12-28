/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open scoped RealInnerProductSpace

namespace Optimlib.ChenYeZhangZhou2019

-- The ambient dimension m = n + 1 includes the scalar coordinate.
variable (n : ℕ)
local notation "V" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The SOC complementarity set Ω on p. 2987. -/
noncomputable def complementaritySet : Set (V × V) :=
  let K := secondOrderCone (EuclideanSpace ℝ (Fin n))
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ ⟪p.1, p.2⟫ = 0}

/-- Chen, Ye, Zhang and Zhou (2019), *Exact formula for the second-order tangent set
of the second-order cone complementarity set*, p. 2988, equation (2).
https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3 -/
theorem mem_complementaritySet_iff (x y : V) :
    (x, y) ∈ complementaritySet n ↔
      coneProjection (secondOrderCone (EuclideanSpace ℝ (Fin n))) (x - y) = x :=
  (secondOrderCone_projection_sub_eq_iff x y).symm

end Optimlib.ChenYeZhangZhou2019

#print axioms Optimlib.ChenYeZhangZhou2019.mem_complementaritySet_iff
