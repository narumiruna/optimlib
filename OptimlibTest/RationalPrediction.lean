import Optimlib

set_option autoImplicit false

open Finset MvPolynomial
open scoped BigOperators

namespace Optimlib.Examples.RationalPrediction

open PolynomialCount PivotRecords

variable {W : ℕ}

theorem shared_parameter [NeZero W] :
    (𝔼 u : Fin 2 → Fin W, if u 0 = u 1 then (1 : ℝ) else 0) ≤ 11 / (W : ℝ) := by
  let a : Fin 2 → MvPolynomial (Fin 1) ℝ := fun _ => -X 0
  let b : Fin 2 → MvPolynomial (Fin 1) ℝ := fun _ => C (-1)
  have ha (i : Fin 2) : (a i).totalDegree ≤ 1 := by simp [a]
  have hb (i : Fin 2) : (b i).totalDegree ≤ 1 := by simp [b]
  have hfit (u : Fin 2 → Fin W) (hu : u 0 = u 1) :
      ∃ x : Fin 1 → ℝ, ∀ i, eval x (b i) ≠ 0 ∧
        |eval x (a i) / eval x (b i) - (u i).val| < 1 / 2 := by
    refine ⟨fun _ => (u 0).val, fun i => ?_⟩
    fin_cases i <;> norm_num [a, b, hu]
  have h := expect_le_of_rational_predictions (fun u => u 0 = u 1) a b ha hb
    (by simp) hfit
  norm_num at h
  exact h

theorem midpoint_collision :
    (∀ (u : Fin 1 → Fin 2) i, |(1 : ℝ) / 2 - (u i).val| ≤ 1 / 2) ∧
    (4 * 0 * 1 * (2 - 1) + 3) ^ 0 < Fintype.card (Fin 1 → Fin 2) := by
  constructor
  · intro u i
    generalize u i = v
    fin_cases v <;> norm_num
  · norm_num [Fintype.card_fun]

theorem read_complement :
    HasPredictions (fun u : Fin 2 → Fin W => u) {0} 0 0 (fun u => u 0 = u 1) := by
  intro z
  let j : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} := ⟨1, by decide⟩
  refine ⟨fun _ => C ((z j).val : ℝ), fun _ => 1,
    fun _ => (totalDegree_C _).le, by simp, ?_⟩
  intro u hu hz
  refine ⟨0, fun i => ?_⟩
  have hi : i.val = 0 := mem_singleton.mp i.property
  have he : u 1 = z j := hz j
  norm_num [hi, hu, he]

private theorem rank_two : rank 2 = 2 := by
  have hl := le_size_rank 2
  have hu := rank_le_self 2
  generalize rank 2 = r at *
  interval_cases r <;> norm_num [size] at *

def uncapped : Active 2 2 :=
  ⟨(0, true, some 1, ⟨{1}, by simp [rank_two]⟩), Or.inr (by simp [rank_two])⟩

def capped : Active 2 2 :=
  ⟨(0, true, none, ⟨univ, by simp [rank_two]⟩), Or.inl (by simp [rank_two])⟩

theorem uncapped_entries :
    entries uncapped = {(0, s(1, 1)), (1, s(1, 1))} ∧
      params 2 1 (trailing uncapped).card = 1 := by
  constructor
  · decide
  · norm_num [params, trailing, uncapped, rank_two, size]

theorem capped_entries :
    (entries capped).card = 3 ∧ params 2 1 (trailing capped).card = 1 := by
  rw [card_entries]
  norm_num [columns, trailing, capped, rank_two, params, size]

theorem pivot_error_budgets :
    predictionBound capped 0 = 1 / 8 ∧ predictionBound uncapped 0 = 3 / 16 ∧
      predictionBound uncapped 1 = 1 / 16 := by
  norm_num [predictionBound, capped, uncapped]

theorem both_predictions (base : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
    (c : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (δ : ℝ)
    (E : Submodule ℝ (Fin 2 → ℝ)) (he : Module.finrank ℝ E = 1) :
    HasPredictions (fun u : SymmetricGrid 2 2 W => Function.uncurry u) (entries capped) 1 8
      (fun u => Fits capped (draw base u) c b δ E) ∧
    HasPredictions (fun u : SymmetricGrid 2 2 W => Function.uncurry u) (entries uncapped) 1 8
      (fun u => Fits uncapped (draw base u) c b δ E) := by
  constructor
  · rw [← capped_entries.2]
    exact has_predictions (by decide) le_rfl capped base c b δ E he
  · rw [← uncapped_entries.2]
    exact has_predictions (by decide) le_rfl uncapped base c b δ E he

theorem joint_grid [NeZero W] :
    (𝔼 u : SymmetricGrid 2 2 W, if u 0 s(1, 1) = u 1 s(1, 1) then (1 : ℝ) else 0) ≤
      2 ^ 268 / (W : ℝ) := by
  let bad (u : SymmetricGrid 2 2 W) := u 0 s(1, 1) = u 1 s(1, 1)
  let event (t : Active 2 2) (u : SymmetricGrid 2 2 W) := t = uncapped ∧ bad u
  have hfit (t : Active 2 2) : HasPredictions (fun u => Function.uncurry u)
      (entries t) (params 2 1 (trailing t).card) (3 * 2) (event t) := by
    intro z
    by_cases ht : t = uncapped
    · subst t
      rw [uncapped_entries.2]
      refine ⟨fun _ => X 0, fun _ => 1, by simp, by simp, ?_⟩
      intro u hu _
      refine ⟨fun _ => (u 0 s(1, 1)).val, fun i => ?_⟩
      obtain ⟨i, hi⟩ := i
      rw [uncapped_entries.1, mem_insert, mem_singleton] at hi
      have he : u 0 s(1, 1) = u 1 s(1, 1) := hu.2
      rcases hi with rfl | rfl <;> norm_num [Function.uncurry, he]
    · exact ⟨fun _ => 0, fun _ => 1, by simp, by simp, fun _ hu => (ht hu.1).elim⟩
  have h := expect_le_of_predictions (n := 2) (m := 2) (s := 1) (C := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) bad event
    (fun _ hu => ⟨uncapped, rfl, hu⟩) hfit
  rw [show (8 + (4 * 3 ^ 2 + 6) * 3) * 2 = (268 : ℕ) by decide,
    show 2 - 1 = (1 : ℕ) by decide, pow_one, Nat.cast_ofNat] at h
  exact h

end Optimlib.Examples.RationalPrediction

#print axioms Optimlib.PolynomialCount.card_le_of_diagonal_system
#print axioms Optimlib.PolynomialCount.exists_stationary_system
#print axioms Optimlib.PolynomialCount.exists_sign_maxima
#print axioms Optimlib.PolynomialCount.card_le_of_strict_signs
#print axioms Optimlib.PolynomialCount.card_le_of_rational_predictions
#print axioms Optimlib.PolynomialCount.expect_le_of_rational_predictions
#print axioms Optimlib.PolynomialCount.expect_le_of_rational_predictions_of_size
#print axioms Optimlib.PolynomialCount.HasPredictions
#print axioms Optimlib.PolynomialCount.HasPredictions.expect_le
#print axioms Optimlib.PolynomialCount.expect_le_of_prediction_cover
#print axioms Optimlib.PivotRecords.size
#print axioms Optimlib.PivotRecords.size_succ
#print axioms Optimlib.PivotRecords.exists_size_ge
#print axioms Optimlib.PivotRecords.rank
#print axioms Optimlib.PivotRecords.rank_le_self
#print axioms Optimlib.PivotRecords.rank_le_of_lt_size
#print axioms Optimlib.PivotRecords.le_size_rank
#print axioms Optimlib.PivotRecords.size_lt_of_lt_rank
#print axioms Optimlib.PivotRecords.size_rank_le
#print axioms Optimlib.PivotRecords.Record
#print axioms Optimlib.PivotRecords.card
#print axioms Optimlib.PivotRecords.card_le
#print axioms Optimlib.PivotRecords.columns
#print axioms Optimlib.PivotRecords.params
#print axioms Optimlib.PivotRecords.counts_of_lt_rank
#print axioms Optimlib.PivotRecords.counts
#print axioms Optimlib.PivotRecords.Active
#print axioms Optimlib.PivotRecords.trailing
#print axioms Optimlib.PivotRecords.entries
#print axioms Optimlib.PivotRecords.card_entries
#print axioms Optimlib.PivotRecords.entries_trailing
#print axioms Optimlib.PivotRecords.expect_le_of_predictions
#print axioms Optimlib.Examples.RationalPrediction.shared_parameter
#print axioms Optimlib.Examples.RationalPrediction.midpoint_collision
#print axioms Optimlib.Examples.RationalPrediction.read_complement
#print axioms Optimlib.Examples.RationalPrediction.uncapped
#print axioms Optimlib.Examples.RationalPrediction.capped
#print axioms Optimlib.Examples.RationalPrediction.uncapped_entries
#print axioms Optimlib.Examples.RationalPrediction.capped_entries
#print axioms Optimlib.Examples.RationalPrediction.pivot_error_budgets
#print axioms Optimlib.Examples.RationalPrediction.both_predictions
#print axioms Optimlib.Examples.RationalPrediction.joint_grid
