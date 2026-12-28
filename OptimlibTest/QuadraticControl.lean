/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib.Examples

/-- Hilbert-space optimal controls solve the adjoint equation, and every starting point
converges to the same solution. No finite-dimensionality hypothesis is needed. -/
theorem quadraticControl_hilbert {U Y : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (A : U →L[ℝ] Y) (b : Y) {r : ℝ} (hr : 0 < r) :
    ∃! u, A.adjoint (A u) + r • u = A.adjoint b ∧
      (u, A u) ∈ minimizers (quadraticTracking b r) {p : U × Y | p.2 = A p.1} ∧
      ∀ u₀, Tendsto (gradientDescent (tikhonov A b r) (‖A‖ ^ 2 + r)⁻¹ u₀) atTop (𝓝 u) := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_tikhonov A b hr
  refine ⟨u, ⟨(mem_minimizers_tikhonov_iff _ _ hr.le _).mp hu, ?_,
    fun u₀ => gradientDescent_tikhonov_tendsto A b hr u₀ hu⟩, ?_⟩
  · exact (mem_minimizers_quadraticTracking_iff _ _ _ _ _).mpr ⟨rfl, hu⟩
  · exact fun v hv => huniq v ((mem_minimizers_quadraticTracking_iff _ _ _ _ _).mp hv.2.1).2

/-- With identity dynamics and unit weight, target six gives control and state three. -/
theorem quadraticControl_identity :
    minimizers (quadraticTracking (6 : ℝ) 1) {p : ℝ × ℝ | p.2 = p.1} = {(3, 3)} := by
  have h := minimizers_quadraticTracking (ContinuousLinearMap.id ℝ ℝ) 6 1
  rw [minimizers_tikhonov_id _ zero_le_one, image_singleton] at h
  norm_num at h
  exact h

/-- The identity example has `L = 2` and `m = 1`, so the gap bound halves per step. -/
theorem quadraticControl_identity_rate (k : ℕ) :
    let f := tikhonov (ContinuousLinearMap.id ℝ ℝ) 6 1
    f (gradientDescent f 2⁻¹ 0 k) - f 3 ≤ (1 / 2) ^ k * (f 0 - f 3) := by
  intro f
  have h := gradientDescent_tikhonov_gap_le_geometric (ContinuousLinearMap.id ℝ ℝ) 6
    zero_lt_one 0 3 k
  norm_num [ContinuousLinearMap.norm_id, f] at h ⊢
  exact h

/-- At zero weight the zero state map admits distinct optimal controls with the same state. -/
theorem quadraticControl_zero_nonunique :
    ¬ (∃! u, u ∈ minimizers (tikhonov (0 : ℝ →L[ℝ] ℝ) 1 0) univ) ∧
    ¬ (∃! p, p ∈ minimizers (quadraticTracking (1 : ℝ) 0) {p : ℝ × ℝ | p.2 = 0}) := by
  refine ⟨not_existsUnique_tikhonov_zero _, fun h => ?_⟩
  have hm (x : ℝ) : (x, (0 : ℝ)) ∈ minimizers (quadraticTracking (1 : ℝ) 0)
      {p : ℝ × ℝ | p.2 = 0} := by
    apply (mem_minimizers_quadraticTracking_iff (0 : ℝ →L[ℝ] ℝ) 1 0 x 0).mpr
    exact ⟨rfl, by rw [minimizers_tikhonov_zero]; exact mem_univ x⟩
  exact zero_ne_one (congrArg Prod.fst (h.unique (hm 0) (hm 1)))

end Optimlib.Examples

#print axioms Optimlib.quadraticTracking
#print axioms Optimlib.tikhonov
#print axioms Optimlib.mem_minimizers_quadraticTracking_iff
#print axioms Optimlib.minimizers_quadraticTracking
#print axioms Optimlib.strongConvexOn_tikhonov
#print axioms Optimlib.hasGradientAt_tikhonov
#print axioms Optimlib.lipschitzWith_gradient_tikhonov
#print axioms Optimlib.mem_minimizers_tikhonov_iff
#print axioms Optimlib.existsUnique_tikhonov
#print axioms Optimlib.existsUnique_quadraticTracking
#print axioms Optimlib.minimizers_tikhonov_id
#print axioms Optimlib.minimizers_tikhonov_zero
#print axioms Optimlib.not_existsUnique_tikhonov_zero
#print axioms Optimlib.gradientDescent_tikhonov_gap_le_geometric
#print axioms Optimlib.gradientDescent_tikhonov_tendsto
#print axioms Optimlib.Examples.quadraticControl_hilbert
#print axioms Optimlib.Examples.quadraticControl_identity
#print axioms Optimlib.Examples.quadraticControl_identity_rate
#print axioms Optimlib.Examples.quadraticControl_zero_nonunique
