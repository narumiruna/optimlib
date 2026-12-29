/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Problem.NearestPoint

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def IsVISolution (S : Set H) (F : H → H) (x : H) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, 0 ≤ ⟪F x, y - x⟫

variable {S : Set H} {t : ℝ}

theorem isVISolution_iff_mem_minimizers (hc : Convex ℝ S) (ht : 0 < t) (F : H → H) (x : H) :
    IsVISolution S F x ↔ x ∈ minimizers (halfSquaredDist (x - t • F x)) S := by
  rw [mem_minimizers_halfSquaredDist_iff hc, sub_sub_cancel]
  simp only [IsVISolution, real_inner_smul_left, mul_nonneg_iff_of_pos_left ht]

variable [CompleteSpace H]

theorem isVISolution_iff_projection_eq (hne : S.Nonempty) (hcl : IsClosed S) (hc : Convex ℝ S)
    (ht : 0 < t) (F : H → H) (x : H) :
    IsVISolution S F x ↔ (existsUnique_nearestPoint hne hcl hc (x - t • F x)).choose = x := by
  rw [isVISolution_iff_mem_minimizers hc ht, ExistsUnique.choose_eq_iff]

theorem isVISolution_iff_coneProjection_eq (K : ProperCone ℝ H) (ht : 0 < t) (F : H → H) (x : H) :
    IsVISolution (K : Set H) F x ↔ coneProjection K (x - t • F x) = x := by
  rw [isVISolution_iff_mem_minimizers K.convex ht, mem_minimizers_iff_coneProjection]

end Optimlib
