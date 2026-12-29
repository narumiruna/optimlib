/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Attainment without exact relaxation

The unbounded ray `2x ≥ 1` has infinitely many integer points. The LP and IP
both attain their minima for cost `x`, at different points. Changing the cost
or adding a row shows why a lower bound and integer feasibility are needed.
-/

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.IntegerAttainment

open IntegerPolyhedron Matrix

local notation "Line" => EuclideanSpace ℝ (Fin 1)
local notation "IntLine" => Fin 1 → ℤ

/-- The nonnegative relaxation of `2x ≥ 1`. -/
def ray : Set Line := P !![-2] ![-1]

/-- The LP starts at one half. -/
theorem mem_ray (x : Line) : x ∈ ray ↔ 1 / 2 ≤ x 0 := by
  rw [ray, mem_P_iff]
  change ((∀ i, 0 ≤ x i) ∧ _) ↔ _
  norm_num [Fin.forall_fin_one, Pi.le_def, integerPoint, mulVec, dotProduct]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

/-- The first feasible integer is one. -/
theorem mem_integer_ray (z : IntLine) : z ∈ Z ray ↔ 1 ≤ z 0 := by
  rw [mem_Z_iff, mem_ray, ι_apply]
  constructor
  · intro h
    have hi : 1 ≤ 2 * z 0 := by exact_mod_cast (show (1 : ℝ) ≤ 2 * z 0 by linarith)
    omega
  · intro h
    exact (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (by exact_mod_cast h)

/-- Finite representatives suffice even though no finite list covers the integer ray. -/
theorem unbounded_ray :
    ¬ Bornology.IsBounded ray ∧ (Z ray).Infinite ∧
      ∃ T : Finset IntLine, Z ray = (T : Set IntLine) + Z (P !![-2] 0) := by
  have hne : ray.Nonempty := ⟨!₂[1], (mem_ray _).mpr (by norm_num)⟩
  have hrec : recessionCone ray = P !![-2] 0 := recessionCone_P hne
  refine ⟨?_, ?_, ?_⟩
  · intro hb
    have hd : (!₂[1] : Line) ∈ recessionCone ray := by
      rw [hrec, mem_P_iff]
      constructor
      · intro i; fin_cases i; norm_num
      · norm_num [Pi.le_def, Fin.forall_fin_one, integerPoint, mulVec, dotProduct]
    rw [recessionCone_eq_singleton_of_isBounded hne hb, Set.mem_singleton_iff] at hd
    exact one_ne_zero (congrArg (fun x : Line => x 0) hd)
  · let f : ℕ → IntLine := fun k => ![(k : ℤ) + 1]
    have hf : Function.Injective f := by
      intro a b hab
      have he : (a : ℤ) + 1 = b + 1 := congrFun hab 0
      omega
    refine (Set.infinite_range_of_injective hf).mono (Set.range_subset_iff.mpr fun k => ?_)
    exact (mem_integer_ray _).mpr (by simp [f])
  · rw [← hrec]
    exact exists_finset_add_recessionCone _ _

/-- Attainment on the integer ray for an arbitrary nonnegative real coefficient. -/
theorem attained_on_ray (c : Line) (hc : 0 ≤ c 0) :
    (minimizers (fun z => ⟪c, ι z⟫) (Z ray)).Nonempty := by
  refine integer_minimizers_nonempty_of_bddBelow unbounded_ray.2.1.nonempty ⟨0, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz' : 0 ≤ ι z 0 := (mem_Z_iff.mp hz).1 0
  simpa [PiLp.inner_apply, Real.inner_apply] using mul_nonneg hz' hc

/-- Both minima are attained, but the LP value `1/2` is strictly below the IP value `1`. -/
theorem strict_relaxation_gap :
    let c : Line := !₂[1]
    ![1] ∈ minimizers (fun z => ⟪c, ι z⟫) (Z ray) ∧
      (!₂[1 / 2] : Line) ∈ minimizers (fun x => ⟪c, x⟫) ray ∧
      optimalValue (fun z => ⟪c, ι z⟫) (Z ray) = 1 ∧
      optimalValue (fun x => ⟪c, x⟫) ray = ((1 / 2 : ℝ) : EReal) ∧
      optimalValue (fun x => ⟪c, x⟫) ray < optimalValue (fun z => ⟪c, ι z⟫) (Z ray) := by
  intro c
  have hcost (x : Line) : ⟪c, x⟫ = x 0 := by simp [c, PiLp.inner_apply]
  obtain ⟨z, hz⟩ := attained_on_ray c zero_le_one
  have hle : ⟪c, ι z⟫ ≤ ⟪c, ι ![1]⟫ := hz.2 ((mem_integer_ray _).mpr le_rfl)
  rw [hcost, hcost, ι_apply, ι_apply, Int.cast_le] at hle
  have he : z = ![1] := by
    funext i
    fin_cases i
    exact le_antisymm hle ((mem_integer_ray z).mp hz.1)
  subst z
  have hx : (!₂[1 / 2] : Line) ∈ minimizers (fun x => ⟪c, x⟫) ray := by
    refine ⟨(mem_ray _).mpr le_rfl, fun x h => ?_⟩
    simpa [hcost] using (mem_ray _).mp h
  refine ⟨hz, hx, ?_⟩
  rw [(mem_minimizers_iff_optimalValue.mp hz).2, (mem_minimizers_iff_optimalValue.mp hx).2,
    EReal.coe_lt_coe_iff, hcost, hcost]
  norm_num

/-- Reversing the cost on the same feasible set destroys the lower bound and attainment. -/
theorem negative_cost :
    let c : Line := !₂[-1]
    ¬ BddBelow ((fun z => ⟪c, ι z⟫) '' Z ray) ∧
      minimizers (fun z => ⟪c, ι z⟫) (Z ray) = ∅ := by
  intro c
  have h : ¬ (minimizers (fun z => ⟪c, ι z⟫) (Z ray)).Nonempty := by
    rintro ⟨z, hz⟩
    have hz' := (mem_integer_ray _).mp hz.1
    have hnext : ![z 0 + 1] ∈ Z ray := (mem_integer_ray _).mpr (by simp; omega)
    have hle := hz.2 hnext
    norm_num [c, PiLp.inner_apply, Real.inner_apply] at hle
  exact ⟨fun hb => h (integer_minimizers_nonempty_of_bddBelow unbounded_ray.2.1.nonempty hb),
    Set.not_nonempty_iff_eq_empty.mp h⟩

/-- Adding `2x ≤ 1` keeps LP feasibility but leaves no integer minimizer despite a lower bound. -/
theorem no_integer_point :
    let S := P !![-2; 2] ![-1, 1]
    let c : Line := !₂[1]
    S.Nonempty ∧ Z S = ∅ ∧ BddBelow ((fun z => ⟪c, ι z⟫) '' Z S) ∧
      minimizers (fun z => ⟪c, ι z⟫) (Z S) = ∅ := by
  intro S c
  have hs (x : Line) : x ∈ S ↔ x 0 = 1 / 2 := by
    change ((∀ i, 0 ≤ x i) ∧ _ ≤ integerPoint ![-1, 1]) ↔ _
    norm_num [Fin.forall_fin_one, Fin.forall_fin_two, Pi.le_def, integerPoint, mulVec, dotProduct]
    constructor
    · rintro ⟨_, hl, hu⟩; linarith
    · intro h; rw [h]; norm_num
  have hz : Z S = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun z h => ?_
    have hh := (hs (ι z)).mp h
    rw [ι_apply] at hh
    have he : 2 * z 0 = 1 := by exact_mod_cast (show (2 : ℝ) * z 0 = 1 by linarith)
    omega
  refine ⟨⟨!₂[1 / 2], (hs _).mpr rfl⟩, hz, ?_⟩
  simp [hz, minimizers]

end Optimlib.Examples.IntegerAttainment

#print axioms Optimlib.IntegerPolyhedron.recessionCone_P
#print axioms Optimlib.IntegerPolyhedron.exists_finset_add_recessionCone
#print axioms Optimlib.integer_minimizers_nonempty_of_bddBelow
#print axioms Optimlib.Examples.IntegerAttainment.ray
#print axioms Optimlib.Examples.IntegerAttainment.mem_ray
#print axioms Optimlib.Examples.IntegerAttainment.mem_integer_ray
#print axioms Optimlib.Examples.IntegerAttainment.unbounded_ray
#print axioms Optimlib.Examples.IntegerAttainment.attained_on_ray
#print axioms Optimlib.Examples.IntegerAttainment.strict_relaxation_gap
#print axioms Optimlib.Examples.IntegerAttainment.negative_cost
#print axioms Optimlib.Examples.IntegerAttainment.no_integer_point
