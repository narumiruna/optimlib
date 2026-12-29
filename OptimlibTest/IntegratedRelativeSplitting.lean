/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Relative interior gives a Douglas–Rachford certificate on transverse axes

Minimize the first coordinate on the horizontal axis, plus the indicator of the
vertical axis. Neither function is continuous at a point of its domain. The
iteration reaches a nonzero fixed point in one step; its shadow is the origin.
-/

set_option autoImplicit false

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.RelativeSplitting

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A linear cost on the axis where coordinate `i` vanishes, infinite elsewhere. -/
noncomputable def cost (i : Fin 2) (x : Plane) : EReal := if x i = 0 then ↑(x 0) else ⊤

local notation "f" => cost 1
local notation "g" => cost 0

private noncomputable def axis (i : Fin 2) := (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).ker

private theorem domain (i : Fin 2) : effectiveDomain (cost i) = (axis i : Set Plane) := by
  ext x
  change cost i x ≠ ⊤ ↔ x i = 0
  by_cases h : x i = 0 <;> simp [cost, h]

private theorem proper (i : Fin 2) : IsProperFunction (cost i) := by
  refine ⟨fun x => ?_, 0, by rw [domain]; exact (axis i).zero_mem⟩
  unfold cost
  split <;> simp

private theorem epi (i : Fin 2) : realEpigraph (cost i) =
    {p : Plane × ℝ | p.1 i = 0} ∩ {p | p.1 0 ≤ p.2} := by
  ext p
  by_cases h : p.1 i = 0 <;> simp [mem_realEpigraph, cost, h]

private theorem closed (i : Fin 2) : LowerSemicontinuous (cost i) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, epi]
  exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_snd)

private theorem convex (i : Fin 2) : Convex ℝ (realEpigraph (cost i)) := by
  rw [epi]
  rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩ a b ha hb _
  change x.1 i = 0 at hx
  change y.1 i = 0 at hy
  constructor
  · change a * x.1 i + b * y.1 i = 0
    rw [hx, hy, mul_zero, mul_zero, zero_add]
  · exact add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)

theorem discontinuous (i : Fin 2) (x : Plane) (hx : x ∈ effectiveDomain (cost i)) :
    ¬ ContinuousAt (cost i) x := by
  intro hc
  have hi : x ∈ interior (axis i : Set Plane) := by
    rw [← domain, mem_interior_iff_mem_nhds]
    exact hc.eventually_ne (mem_effectiveDomain.mp hx)
  have hi' : EuclideanSpace.single i 1 ∈ axis i := by
    rw [(axis i).eq_top_of_nonempty_interior ⟨_, hi⟩]
    exact Submodule.mem_top
  change (EuclideanSpace.single i (1 : ℝ)) i = 0 at hi'
  simp [EuclideanSpace.single] at hi'

private theorem ri (i : Fin 2) : (0 : Plane) ∈ intrinsicInterior ℝ (effectiveDomain (cost i)) := by
  rw [domain]
  have h : affineSpan ℝ (axis i : Set Plane) ≤ (axis i).toAffineSubspace :=
    affineSpan_le.mpr (Subset.refl _)
  exact mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨(axis i).zero_mem,
    mem_of_superset self_mem_nhdsWithin h⟩

theorem sum_eq (x : Plane) : (f + g) x = convexIndicator {0} x := by
  by_cases h : x = 0
  · simp [h, cost]
  have h' : ¬(x 0 = 0 ∧ x 1 = 0) := by
    rintro ⟨h0, h1⟩
    apply h
    ext i
    fin_cases i
    · exact h0
    · exact h1
  rw [convexIndicator_of_notMem (show x ∉ ({0} : Set Plane) from h)]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp_all [cost]

theorem minimum (x : Plane) : IsMinOn (f + g) univ x ↔ x = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hx
    by_contra hn
    have h := hx 0
    rw [sum_eq, sum_eq, convexIndicator_of_notMem (show x ∉ ({0} : Set Plane) from hn)] at h
    simp at h
  · rintro rfl y
    rw [sum_eq, sum_eq]
    by_cases hy : y = 0 <;> simp [convexIndicator, hy]

theorem split : (0 : Plane) ∈ convexSubdiff f 0 + convexSubdiff g 0 := by
  have h : IsProperFunction (f + g) := by
    rw [funext sum_eq, isProperFunction_convexIndicator_iff]
    exact singleton_nonempty 0
  rw [← convexSubdiff_add_of_ri (proper 1) (proper 0) (convex 1) (convex 0)
    (by rw [domain]; exact (axis 1).zero_mem) (by rw [domain]; exact (axis 0).zero_mem)
    ⟨0, ri 1, ri 0⟩, zero_mem_convexSubdiff_iff h]
  exact (minimum 0).mpr rfl

variable {t : ℝ}

theorem first (ht : 0 < t) (x : Plane) : prox f t x = !₂[x 0 - t, 0] := by
  apply (prox_eq_iff (proper 1) (convex 1) (closed 1) ht x _).mpr
  have he : f !₂[x 0 - t, 0] = ↑(x 0 - t : ℝ) := by rw [cost, ite_eq_left (by simp)]; rfl
  refine ⟨by rw [he]; exact EReal.coe_ne_top _, by rw [he]; exact EReal.coe_ne_bot _, fun y => ?_⟩
  by_cases hy : y 1 = 0
  · rw [he, cost, ite_eq_left hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
    simp [PiLp.inner_apply, Fin.sum_univ_two, ht.ne', hy]
  · simp [cost, hy]

theorem second (ht : 0 < t) (x : Plane) : prox g t x = !₂[0, x 1] := by
  apply (prox_eq_iff (proper 0) (convex 0) (closed 0) ht x _).mpr
  refine ⟨by simp [cost], by simp [cost], fun y => ?_⟩
  by_cases hy : y 0 = 0 <;> simp [cost, hy, PiLp.inner_apply, Fin.sum_univ_two]

theorem one_step (ht : 0 < t) (x : Plane) :
    douglasRachford (prox f t) (prox g t) x = !₂[t, 0] := by
  simp only [douglasRachford, reflectedResolvent, first ht, second ht]
  ext i
  fin_cases i <;> simp

theorem convergence (ht : 0 < t) (x : Plane) :
    let T := douglasRachford (prox f t) (prox g t)
    Tendsto (fun n => T^[n] x) atTop (𝓝 !₂[t, 0]) ∧
    Tendsto (fun n => prox f t (T^[n] x)) atTop (𝓝 0) := by
  obtain ⟨q, hq, hm, h, hs⟩ := douglasRachford_prox_tendsto (proper 1) (proper 0)
    (convex 1) (convex 0) (closed 1) (closed 0) ht split x
  rw [(minimum _).mp hm] at hs
  rw [one_step ht] at hq
  exact ⟨hq.symm ▸ h, hs⟩

end Optimlib.Examples.RelativeSplitting

#print axioms Optimlib.Examples.RelativeSplitting.cost
#print axioms Optimlib.Examples.RelativeSplitting.discontinuous
#print axioms Optimlib.Examples.RelativeSplitting.sum_eq
#print axioms Optimlib.Examples.RelativeSplitting.minimum
#print axioms Optimlib.Examples.RelativeSplitting.split
#print axioms Optimlib.Examples.RelativeSplitting.first
#print axioms Optimlib.Examples.RelativeSplitting.second
#print axioms Optimlib.Examples.RelativeSplitting.one_step
#print axioms Optimlib.Examples.RelativeSplitting.convergence
