/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.ActiveSetQP

local notation "I₁" => ContinuousLinearMap.id ℝ ℝ
local notation "noEq" => (0 : Empty → ℝ)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- Empty families give zero row maps and no restriction on the full step. -/
theorem empty_rows (a b : Empty → ℝ) (x p : ℝ) (w : EuclideanSpace ℝ Empty) :
    rowMap a x = 0 ∧ (rowMap a).adjoint w = 0 ∧ blockingStep a b x p = 1 := by
  have hW : WorkingSet a b noEq 0 ∅ x :=
    ⟨by simp [mem_qpFeasible_iff], by simp, linearIndependent_empty_type⟩
  have hp : WorkingStep I₁ (x + p) a noEq ∅ x p 0 := by
    refine ⟨?_, workingRows_tangent_iff.mpr (by simp)⟩
    simp
  have hm := blockingStep_maximal hW hp
  exact ⟨PiLp.ext (fun i => nomatch i), by simp [adjoint_rowMap_apply],
    le_antisymm hm.1.1.2 (hm.2 ⟨by simp, by simp [mem_qpFeasible_iff]⟩)⟩

/-- A nonzero multiplier cancels on repeated rows. Arbitrary right sides are impossible. -/
theorem repeated_rows :
    let a : Fin 2 → ℝ := fun _ => 1
    let w : Plane := !₂[1, -1]
    w ≠ 0 ∧ (rowMap a).adjoint w = 0 ∧ ¬ Function.Surjective (rowMap a) := by
  intro a w
  refine ⟨fun h => one_ne_zero (congrArg (fun y : Plane => y 0) h), ?_, ?_⟩
  · norm_num [adjoint_rowMap_apply, a, w, Fin.sum_univ_two]
  · rw [surjective_rowMap_iff]
    exact fun h => (show (0 : Fin 2) ≠ 1 by decide) (h.injective rfl)

/-- For `q(x) = x²/2 - 2x` at zero, the tangent minimizer is 2. The upper bound
`x ≤ 1` cuts the step in half and becomes an independent working row. -/
theorem half_step :
    let a : Unit → ℝ := fun _ => 1
    let b : Unit → ℝ := fun _ => 1
    let t := blockingStep a b 0 2
    WorkingStep I₁ 2 a noEq ∅ 0 2 0 ∧ minimizers (quadraticObjective I₁ 2) univ = {2} ∧
      t = 1 / 2 ∧ WorkingSet a b noEq 0 {()} 1 ∧
      quadraticObjective I₁ 2 (0 + t • (2 : ℝ)) < quadraticObjective I₁ 2 0 := by
  intro a b t
  have hW : WorkingSet a b noEq 0 ∅ 0 :=
    ⟨by simp [mem_qpFeasible_iff, b], by simp, linearIndependent_empty_type⟩
  have hp : WorkingStep I₁ 2 a noEq ∅ 0 2 0 :=
    ⟨by simp, workingRows_tangent_iff.mpr (by simp)⟩
  have hm := blockingStep_maximal hW hp
  have ht : t = 1 / 2 := by
    apply le_antisymm
    · have hf := (mem_qpFeasible_iff.mp hm.1.2).1 ()
      norm_num [a, b, Real.inner_apply] at hf
      dsimp [t, a, b]
      linarith only [hf]
    · exact hm.2 ⟨by norm_num, by norm_num [mem_qpFeasible_iff, a, b, Real.inner_apply]⟩
  obtain ⟨i, _, _, hi⟩ := hW.insert_blocker hp (show t < 1 by norm_num [ht])
  change WorkingSet a b noEq 0 {()} (0 + t • (2 : ℝ)) at hi
  rw [show 0 + t • (2 : ℝ) = 1 by norm_num [ht]] at hi
  have hQ : ∀ u, u ≠ 0 → 0 < ⟪I₁ u, u⟫ := fun _ => real_inner_self_pos.mpr
  refine ⟨hp, ?_, ht, hi, hp.strict_decrease (fun _ _ => rfl) hQ (by norm_num) ?_⟩
  · simpa [workingRows_tangent_iff] using WorkingStep.minimizers_model hp (fun _ _ => rfl) hQ
  · norm_num [ht]

/-- The same problem at 1 with its tight row missing has nonzero direction but
zero blocking step. The objective therefore does not strictly decrease. -/
theorem omitted_tight_row :
    let a : Unit → ℝ := fun _ => 1
    let b : Unit → ℝ := fun _ => 1
    let t := blockingStep a b 1 1
    WorkingStep I₁ 2 a noEq ∅ 1 1 0 ∧ t = 0 ∧
      ¬ quadraticObjective I₁ 2 (1 + t • (1 : ℝ)) < quadraticObjective I₁ 2 1 := by
  intro a b t
  have hW : WorkingSet a b noEq 0 ∅ 1 :=
    ⟨by simp [mem_qpFeasible_iff, a, b], by simp, linearIndependent_empty_type⟩
  have hp : WorkingStep I₁ 2 a noEq ∅ 1 1 0 :=
    ⟨by norm_num, workingRows_tangent_iff.mpr (by simp)⟩
  have hm := blockingStep_maximal hW hp
  have ht : t = 0 := by
    refine le_antisymm ?_ hm.1.1.1
    have hf := (mem_qpFeasible_iff.mp hm.1.2).1 ()
    simpa [a, b, t, Real.inner_apply] using hf
  exact ⟨hp, ht, by simp [ht]⟩

/-- With `x ≥ 0` in the working set at zero, `q(x) = x²/2 - x` has multiplier
`-1`. After deletion the unique direction is 1, regardless of omitted rows. -/
theorem solve_lower_bound {ι : Type*} [DecidableEq ι] (a : ι → ℝ) (i : ι) (ha : a i = -1) :
    let W : Finset ι := {i}
    let w : EuclideanSpace ℝ (W ⊕ Empty) := WithLp.toLp 2 fun _ => -1
    WorkingSet a 0 noEq 0 W 0 ∧ WorkingStep I₁ 1 a noEq W 0 0 w ∧
      workingMultiplier W w i = -1 ∧ WorkingStep I₁ 1 a noEq ∅ 0 1 0 ∧ ⟪a i, (1 : ℝ)⟫ < 0 := by
  intro W w
  have hW : WorkingSet a 0 noEq 0 W 0 := by
    refine ⟨by simp [mem_qpFeasible_iff], by simp, surjective_rowMap_iff.mp ?_⟩
    intro y
    refine ⟨-y (.inl ⟨i, Finset.mem_singleton_self i⟩), PiLp.ext ?_⟩
    rintro (⟨j, hj⟩ | j)
    · obtain rfl := Finset.mem_singleton.mp hj
      simp [workingRows, ha]
    · exact Empty.elim j
  have hz : WorkingStep I₁ 1 a noEq W 0 0 w := by
    refine ⟨?_, map_zero _⟩
    rw [map_zero, zero_add, adjoint_rowMap_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_empty, add_zero]
    change (-1 : ℝ) • a i = -(0 - 1)
    norm_num [ha]
  have hQ : ∀ u, u ≠ 0 → 0 < ⟪I₁ u, u⟫ := fun _ => real_inner_self_pos.mpr
  have hdrop := workingSet_drop_negative hW hz hQ ⟨i, Finset.mem_singleton_self i⟩ neg_one_lt_zero
  dsimp only [W] at hdrop
  rw [Finset.erase_singleton] at hdrop
  obtain ⟨z, ⟨hp, _, hneg⟩, _⟩ := hdrop
  have hV := hW.subset (Finset.empty_subset W)
  have hone : WorkingStep I₁ 1 a noEq ∅ 0 1 0 :=
    ⟨by simp, workingRows_tangent_iff.mpr (by simp)⟩
  have he := (hV.existsUnique_direction hQ 1).unique (y₁ := z) (y₂ := (1, 0)) hp hone
  rw [he] at hneg
  exact ⟨hW, hz, by simp [workingMultiplier, W, w], hone, hneg⟩

/-- Without a second blocking row, deletion permits the full step to the minimizer 1. -/
theorem delete_then_move :
    let a : Unit → ℝ := fun _ => -1
    let t := blockingStep a 0 0 1
    let S := qpFeasible a 0 noEq 0
    let q := quadraticObjective I₁ 1
    0 ∉ minimizers q S ∧ t = 1 ∧ 0 + t • (1 : ℝ) = 1 ∧ 1 ∈ minimizers q S := by
  intro a t S q
  obtain ⟨hW, _, _, hp, _⟩ := solve_lower_bound a () rfl
  have hV := hW.subset (Finset.empty_subset _)
  have hm := blockingStep_maximal hV hp
  have ht : t = 1 := le_antisymm hm.1.1.2 (hm.2
    ⟨by simp, by norm_num [mem_qpFeasible_iff, a, Real.inner_apply]⟩)
  have hf : (1 : ℝ) ∈ S := by norm_num [S, mem_qpFeasible_iff, a, Real.inner_apply]
  have h1 : WorkingSet a 0 noEq 0 ∅ 1 := ⟨hf, by simp, hV.independent⟩
  have hz : WorkingStep I₁ 1 a noEq ∅ 1 0 0 := ⟨by simp, map_zero _⟩
  have hc := workingSet_zero_step h1 hz (by simp) (fun _ _ => rfl) (fun _ => real_inner_self_nonneg)
  refine ⟨fun h => ?_, ht, by simp [ht], hc.2⟩
  have hlt : q 1 < q 0 := by
    simpa [q] using hp.strict_decrease (fun _ _ => rfl) (fun _ => real_inner_self_pos.mpr)
      one_ne_zero (t := 1) (by simp)
  exact hlt.not_ge (h.2 hf)

/-- The omitted opposite inequality `x ≤ 0` can block the newly computed direction
immediately, even though the direction points strictly inside the deleted row. -/
theorem blocked_after_deletion :
    let a : Fin 2 → ℝ := ![-1, 1]
    WorkingStep I₁ 1 a noEq ∅ 0 1 0 ∧ ⟪a 0, (1 : ℝ)⟫ < 0 ∧ blockingStep a 0 0 1 = 0 := by
  intro a
  obtain ⟨hW, _, _, hp, hneg⟩ := solve_lower_bound a 0 rfl
  have hm := blockingStep_maximal (hW.subset (Finset.empty_subset _)) hp
  refine ⟨hp, hneg, le_antisymm ?_ hm.1.1.1⟩
  simpa [a, Real.inner_apply] using (mem_qpFeasible_iff.mp hm.1.2).1 1

/-- On `0 ≤ x₁ ≤ 1, x₂ = 1`, the point `(1,1)` has inequality multipliers `(1,0)`
and equality multiplier `-1`. Only the upper bound and equality are working rows. -/
theorem mixed_certificate :
    let Q := ContinuousLinearMap.id ℝ Plane
    let a : Fin 2 → Plane := ![EuclideanSpace.single 0 1, EuclideanSpace.single 0 (-1)]
    let b : Fin 2 → ℝ := ![1, 0]
    let d : Unit → Plane := fun _ => EuclideanSpace.single 1 1
    let c : Plane := !₂[2, 0]
    let x : Plane := !₂[1, 1]
    QPCertificate Q c a b d 1 x ![1, 0] (fun _ => -1) ∧
      x ∈ minimizers (quadraticObjective Q c) (qpFeasible a b d 1) := by
  intro Q a b d c x
  let W : Finset (Fin 2) := {0}
  let w : EuclideanSpace ℝ (W ⊕ Unit) := WithLp.toLp 2 (Sum.elim (fun _ => 1) (fun _ => -1))
  have hW : WorkingSet a b d 1 W x := by
    constructor
    · rw [mem_qpFeasible_iff]
      refine ⟨fun i => ?_, fun _ => ?_⟩
      · fin_cases i <;> norm_num [a, b, x, EuclideanSpace.inner_single_left]
      · norm_num [d, x, EuclideanSpace.inner_single_left]
    · intro i hi
      obtain rfl := Finset.mem_singleton.mp hi
      norm_num [a, b, x, EuclideanSpace.inner_single_left]
    · rw [← surjective_rowMap_iff]
      intro y
      refine ⟨!₂[y (.inl ⟨0, Finset.mem_singleton_self _⟩), y (.inr ())], PiLp.ext ?_⟩
      rintro (⟨j, hj⟩ | j)
      · obtain rfl := Finset.mem_singleton.mp hj
        simp [workingRows, a, EuclideanSpace.inner_single_left]
      · simp [workingRows, d, EuclideanSpace.inner_single_left]
  have hz : WorkingStep Q c a d W x 0 w := by
    refine ⟨?_, map_zero _⟩
    rw [map_zero, zero_add, adjoint_rowMap_apply, Fintype.sum_sum_type, Fintype.sum_unique,
      Fintype.sum_unique]
    change (1 : ℝ) • a 0 + (-1 : ℝ) • d () = -(x - c)
    ext i
    fin_cases i <;> norm_num [x, c, a, d, EuclideanSpace.single, PiLp.single_apply]
  have hw : workingMultiplier W w = ![1, 0] := by
    funext i
    fin_cases i <;> simp [workingMultiplier, W, w]
  have hc := workingSet_zero_step hW hz (fun _ => zero_le_one) (fun _ _ => rfl)
    (fun _ => real_inner_self_nonneg)
  rw [hw] at hc
  exact hc

end Optimlib.Examples.ActiveSetQP

#print axioms Optimlib.rowMap
#print axioms Optimlib.rowMap_apply
#print axioms Optimlib.adjoint_rowMap_apply
#print axioms Optimlib.surjective_rowMap_iff
#print axioms Optimlib.workingRows
#print axioms Optimlib.WorkingSet
#print axioms Optimlib.WorkingSet.subset
#print axioms Optimlib.workingRows_tangent_iff
#print axioms Optimlib.blockingStepLimit
#print axioms Optimlib.blockingStep
#print axioms Optimlib.le_blockingStep_iff
#print axioms Optimlib.WorkingStep
#print axioms Optimlib.WorkingSet.existsUnique_direction
#print axioms Optimlib.WorkingStep.minimizers_model
#print axioms Optimlib.WorkingStep.strict_decrease
#print axioms Optimlib.blockingStep_maximal
#print axioms Optimlib.WorkingSet.insert_blocker
#print axioms Optimlib.workingMultiplier
#print axioms Optimlib.workingSet_zero_step
#print axioms Optimlib.workingSet_drop_negative
#print axioms Optimlib.Examples.ActiveSetQP.empty_rows
#print axioms Optimlib.Examples.ActiveSetQP.repeated_rows
#print axioms Optimlib.Examples.ActiveSetQP.half_step
#print axioms Optimlib.Examples.ActiveSetQP.omitted_tight_row
#print axioms Optimlib.Examples.ActiveSetQP.solve_lower_bound
#print axioms Optimlib.Examples.ActiveSetQP.delete_then_move
#print axioms Optimlib.Examples.ActiveSetQP.blocked_after_deletion
#print axioms Optimlib.Examples.ActiveSetQP.mixed_certificate
