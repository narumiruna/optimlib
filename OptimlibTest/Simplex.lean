import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.Simplex

local notation "X" => EuclideanSpace ℝ (Fin 2)

noncomputable def row (a : ℝ) : X →L[ℝ] ℝ := innerSL ℝ (!₂[1, a] : X)

noncomputable def initial (a : ℝ) : LPBasis (row a) where
  basic := {0}
  solve := ContinuousLinearMap.toSpanSingleton ℝ (!₂[1, 0] : X)
  rightInv b := by
    norm_num [row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  support b i hi := by
    fin_cases i <;> simp_all
  leftInv x hx := by
    have hx1 := hx 1 (by decide)
    ext i
    fin_cases i <;> simp [row, PiLp.inner_apply, Fin.sum_univ_two, hx1]

noncomputable def cost : X := !₂[0, -1]

theorem dir (a : ℝ) : (initial a).direction 1 = !₂[-a, 1] := by
  ext i
  fin_cases i <;> norm_num [LPBasis.direction, initial, row, PiLp.inner_apply,
    Real.inner_apply, Fin.sum_univ_two, PiLp.single_apply]

theorem negative (a : ℝ) : (initial a).reducedCost cost 1 < 0 := by
  rw [← LPBasis.cost_direction, dir]
  norm_num [cost, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]

theorem leaves (b : ℝ) : (initial 1).Leaves b 1 0 := by
  unfold LPBasis.Leaves
  rw [dir]
  constructor
  · norm_num
  · intro k hk
    fin_cases k
    · exact le_rfl
    · norm_num at hk

noncomputable def nextBasis : LPBasis (row 1) :=
  (initial 1).pivot ((initial 1).entering (negative 1)) (leaves 1).1

theorem exchange (b : ℝ) : nextBasis.solve b = !₂[0, b] := by
  unfold nextBasis
  rw [LPBasis.pivot_solve, dir]
  ext i
  fin_cases i <;> simp [initial]

theorem optimum : nextBasis.solve 1 ∈ minimizers (fun x => ⟪cost, x⟫) (lpFeasible (row 1) 1) := by
  refine (nextBasis.optimal ?_ ?_).1
  · rw [exchange]
    intro i
    fin_cases i <;> norm_num
  · intro i
    change 0 ≤ nextBasis.reducedCost cost i
    rw [← LPBasis.cost_direction, LPBasis.direction, exchange]
    fin_cases i <;> norm_num [cost, row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two,
      PiLp.single_apply]

theorem degenerate : nextBasis.solve 0 = (initial 1).solve 0 ∧
    nextBasis.basic ≠ (initial 1).basic := by
  refine ⟨by simp, fun h => ?_⟩
  have he : (1 : Fin 2) ∈ nextBasis.basic := by
    change (1 : Fin 2) ∈ (insert 1 ({0} : Set (Fin 2))) \ {0}
    simp
  rw [h] at he
  simp [initial] at he

theorem ray : optimalValue (fun x => ⟪cost, x⟫) (lpFeasible (row (-1)) 1) = ⊥ := by
  apply (initial (-1)).unbounded _ (negative (-1))
  · rw [dir]
    intro i
    fin_cases i <;> norm_num
  · intro i
    fin_cases i <;> norm_num [initial]

theorem bland_degenerate : LPBasis.Bland 0 cost (initial 1) nextBasis := by
  have r : LPBasis.Rule 0 cost (initial 1) 1 0 := by
    refine ⟨by simp, negative 1, ?_, leaves 0, fun k _ => Fin.zero_le k⟩
    intro k hk
    fin_cases k
    · have h := (initial 1).entering hk
      simp [initial] at h
    · exact le_rfl
  exact ⟨1, 0, r, rfl⟩

theorem no_return : ¬ Relation.ReflTransGen (LPBasis.Bland 0 cost) nextBasis (initial 1) :=
  fun p => LPBasis.no_cycle _ _ _ (Relation.TransGen.head' bland_degenerate p)

theorem vertex : nextBasis.solve 1 ∈ (lpFeasible (row 1) 1).extremePoints ℝ :=
  (initial 1).pivot_extreme (by intro i; fin_cases i <;> norm_num [initial])
    ((initial 1).entering (negative 1)) (leaves 1)

theorem pivot_changes_iff (b : ℝ) (hb : 0 ≤ b) :
    nextBasis.solve b ≠ (initial 1).solve b ↔ 0 < b := by
  have hf : 0 ≤ (initial 1).solve b := by
    intro i
    fin_cases i <;> simp [initial, hb]
  simpa [nextBasis, initial] using (initial 1).pivot_ne_iff hf
    ((initial 1).entering (negative 1)) (leaves 1).1

theorem optimal_vertex : ∃ B : LPBasis (row 1),
    B.solve 1 ∈ (lpFeasible (row 1) 1).extremePoints ℝ ∧
    B.solve 1 ∈ minimizers (fun x => ⟪cost, x⟫) (lpFeasible (row 1) 1) := by
  have ha : Function.Surjective (row 1) := fun y => ⟨_, nextBasis.rightInv y⟩
  have hl : BddBelow ((fun x => ⟪cost, x⟫) '' lpFeasible (row 1) 1) := by
    refine ⟨⟪cost, nextBasis.solve 1⟫, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact optimum.2 hx
  obtain ⟨B, hv, hm, _⟩ := LPBasis.exists_optimal_basis ha ⟨_, optimum.1⟩ hl
  exact ⟨B, hv, hm⟩

theorem phaseI_infeasible : ∃ S C : LPBasis (LPBasis.PhaseI.aux (row 1) (-1)),
    0 ≤ S.solve (-1) ∧ 0 < C.solve (-1) none ∧ lpFeasible (row 1) (-1) = ∅ ∧
    ∃ y, 0 ≤ (row 1).adjoint y ∧ ⟪(-1 : ℝ), y⟫ < 0 := by
  let e := Fintype.equivFin (Option (Fin 2))
  let order := LinearOrder.lift' e e.injective
  obtain ⟨S, C, hs, _, _, hd, h⟩ := LPBasis.PhaseI.run (initial 1) (-1)
  rcases h with ⟨hp, he⟩ | ⟨_, hn, hf⟩
  · exact ⟨S, C, hs, hp, he, _, LPBasis.PhaseI.farkas_certificate C hd hp⟩
  let D := LPBasis.PhaseI.restrict C hn
  have hrow := D.rightInv (-1)
  norm_num [row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two] at hrow
  have h0 : 0 ≤ D.solve (-1) 0 := hf 0
  have h1 : 0 ≤ D.solve (-1) 1 := hf 1
  simp only [map_neg, PiLp.neg_apply] at h0 h1
  linarith

theorem two_phase_negative_rhs : ∃ B C : LPBasis (row (-1)),
    0 ≤ B.solve (-1) ∧ Relation.ReflTransGen (LPBasis.Bland (-1) (-cost)) B C ∧
    C.solve (-1) ∈ minimizers (fun x => ⟪-cost, x⟫) (lpFeasible (row (-1)) (-1)) := by
  have hx : (!₂[0, 1] : X) ∈ lpFeasible (row (-1)) (-1) := by
    refine mem_lpFeasible_iff.mpr ⟨?_, ?_⟩
    · norm_num [row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    · intro i; fin_cases i <;> norm_num
  have ha : Function.Surjective (row (-1)) := fun y => ⟨_, (initial (-1)).rightInv y⟩
  rcases LPBasis.two_phase ha (-1) (-cost) with he | ⟨B, C, hb, p, _, ⟨_, hu⟩ | ⟨hm, _⟩⟩
  · rw [he] at hx; contradiction
  · have hl : ((0 : ℝ) : EReal) ≤ optimalValue (fun x => ⟪-cost, x⟫) (lpFeasible (row (-1)) (-1)) := by
      apply le_optimalValue_iff.mpr
      intro x h
      apply EReal.coe_le_coe
      simpa [cost, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two] using
        (show 0 ≤ x 1 from (mem_lpFeasible_iff.mp h).2 1)
    exact False.elim (EReal.coe_ne_bot 0 (le_bot_iff.mp (hl.trans hu.le)))
  · exact ⟨B, C, hb, p, hm⟩

theorem dual_restart : ∃ x y,
    x ∈ minimizers (fun x => ⟪-cost, x⟫) (lpFeasible (row (-1)) (-1)) ∧
    y ∈ minimizers (fun y => -⟪(-1 : ℝ), y⟫) (lpDualFeasible (row (-1)) (-cost)) := by
  have hd : 0 ≤ (initial (-1)).reducedCost (-cost) := by
    intro i
    change 0 ≤ (initial (-1)).reducedCost (-cost) i
    fin_cases i
    · rw [LPBasis.reduced_basic _ _ (by simp [initial])]
    · rw [← LPBasis.cost_direction, inner_neg_left, LPBasis.cost_direction]
      exact neg_nonneg.mpr (negative _).le
  obtain ⟨D, _, _, ⟨_, he⟩ | ⟨hp, hy⟩⟩ := (initial (-1)).dual_simplex (-1) hd
  · obtain ⟨B, _, hb, _, _⟩ := two_phase_negative_rhs
    have h := B.feasible hb
    rw [he] at h
    contradiction
  · exact ⟨_, _, hp, hy⟩

theorem dependent_rows : ∃ x ∈ lpFeasible (0 : X →L[ℝ] ℝ) 0,
    x ∈ minimizers (fun z => ⟪(0 : X), z⟫) (lpFeasible (0 : X →L[ℝ] ℝ) 0) := by
  rcases LPBasis.two_phase_range (0 : X →L[ℝ] ℝ) 0 0 with he | ⟨_, _, C, _, _, _, hr | hm⟩
  · have hx : (0 : X) ∈ lpFeasible (0 : X →L[ℝ] ℝ) 0 := mem_lpFeasible_iff.mpr ⟨rfl, le_rfl⟩
    rw [he] at hx
    contradiction
  · obtain ⟨j, hj, _⟩ := hr.1
    simp [LPBasis.reducedCost] at hj
  · exact ⟨_, hm.1.1, hm.1⟩

theorem shifted : optimalValue (fun x => ⟪cost, x⟫) (lpFeasible (row 1) 3) = ((-3 : ℝ) : EReal) := by
  have hb : 0 ≤ nextBasis.solve 1 + nextBasis.solve 2 := by
    rw [exchange, exchange]
    intro i; fin_cases i <;> norm_num
  have hc : 0 ≤ nextBasis.reducedCost cost + nextBasis.reducedCost 0 := by
    have hz : nextBasis.reducedCost 0 = 0 := by simp [LPBasis.reducedCost]
    rw [hz, add_zero]
    intro i
    change 0 ≤ nextBasis.reducedCost cost i
    rw [← LPBasis.cost_direction, LPBasis.direction, exchange]
    fin_cases i <;> norm_num [cost, row, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two,
      PiLp.single_apply]
  have hv := nextBasis.sensitivity 1 cost 2 0 hb hc
  rw [ContinuousLinearMap.adjoint_inner_left, exchange, exchange] at hv
  norm_num [cost, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two] at hv ⊢
  exact hv

end Optimlib.Examples.Simplex

#print axioms Optimlib.LPBasis.optimal
#print axioms Optimlib.LPBasis.pivot
#print axioms Optimlib.LPBasis.step
#print axioms Optimlib.Examples.Simplex.exchange
#print axioms Optimlib.Examples.Simplex.optimum
#print axioms Optimlib.Examples.Simplex.degenerate
#print axioms Optimlib.Examples.Simplex.ray
#print axioms Optimlib.LPBasis.extreme_iff
#print axioms Optimlib.LPBasis.extreme
#print axioms Optimlib.LPBasis.pivot_extreme
#print axioms Optimlib.LPBasis.pivot_ne_iff
#print axioms Optimlib.LPBasis.exists_optimal_basis
#print axioms Optimlib.LPBasis.PhaseI.farkas_certificate
#print axioms Optimlib.Examples.Simplex.pivot_changes_iff
#print axioms Optimlib.Examples.Simplex.optimal_vertex
#print axioms Optimlib.LPBasis.nondegenerate_termination
#print axioms Optimlib.LPBasis.no_cycle
#print axioms Optimlib.LPBasis.termination
#print axioms Optimlib.LPBasis.PhaseI.run
#print axioms Optimlib.LPBasis.phaseII
#print axioms Optimlib.LPBasis.two_phase
#print axioms Optimlib.LPBasis.two_phase_range
#print axioms Optimlib.LPBasis.dual_simplex
#print axioms Optimlib.LPBasis.revised_solve
#print axioms Optimlib.LPBasis.revised_price
#print axioms Optimlib.LPBasis.revised_cost
#print axioms Optimlib.LPBasis.sensitivity
#print axioms Optimlib.LPBasis.shadow_price
#print axioms Optimlib.Examples.Simplex.no_return
#print axioms Optimlib.Examples.Simplex.vertex
#print axioms Optimlib.Examples.Simplex.phaseI_infeasible
#print axioms Optimlib.Examples.Simplex.two_phase_negative_rhs
#print axioms Optimlib.Examples.Simplex.dual_restart
#print axioms Optimlib.Examples.Simplex.dependent_rows
#print axioms Optimlib.Examples.Simplex.shifted
