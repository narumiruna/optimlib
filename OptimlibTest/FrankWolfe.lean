import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.FrankWolfe

theorem simplex_oracle_tie :
    let e := fun i : Fin 3 => EuclideanSpace.single i (1 : ℝ)
    let f := halfSquaredDist (0 : EuclideanSpace ℝ (Fin 3))
    let oracle := IsLinearMinOracle (probabilitySimplex (Fin 3)) (gradient f (e 0))
    e 1 ≠ e 2 ∧ oracle (e 1) ∧ oracle (e 2) ∧ ¬ oracle (e 0) ∧
      frankWolfeGap f (e 0) (e 1) = frankWolfeGap f (e 0) (e 2) ∧
      frankWolfeGap f (e 0) (e 1) = 1 := by
  intro e f oracle
  have hg : gradient f (e 0) = e 0 := by
    unfold f
    rw [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero]
  have hs (i : Fin 3) (hi : i ≠ 0) : oracle (e i) := by
    unfold oracle
    rw [hg, isLinearMinOracle_single_iff]
    intro j
    simp [e, EuclideanSpace.single, PiLp.single_apply, hi, apply_ite]
  have h₁ := hs 1 (by decide)
  have h₂ := hs 2 (by decide)
  refine ⟨?_, h₁, h₂, ?_, frankWolfeGap_eq h₁ h₂, ?_⟩
  · intro he
    have h := congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 1) he
    norm_num [e, EuclideanSpace.single, PiLp.single_apply] at h
  · intro h
    unfold oracle at h
    rw [hg, isLinearMinOracle_single_iff] at h
    specialize h 1
    norm_num [e, EuclideanSpace.single, PiLp.single_apply] at h
  · rw [frankWolfeGap, hg, inner_sub_right]
    simp [e, EuclideanSpace.inner_single_right, EuclideanSpace.single]

theorem unbounded_no_oracle :
    ¬ Bornology.IsBounded (univ : Set ℝ) ∧ ¬ ∃ s, IsLinearMinOracle univ (1 : ℝ) s := by
  refine ⟨fun hb => not_bddBelow_univ (isBounded_iff_bddBelow_bddAbove.mp hb).1, ?_⟩
  rintro ⟨s, hs⟩
  have h := hs.min (s - 1) (mem_univ _)
  norm_num at h

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem singleton (f : H → ℝ) (a : H) :
    ∃ x s, IsFrankWolfeOrbit {a} f x s ∧
      ∀ k, x k = a ∧ s k = a ∧ frankWolfeGap f (x k) (s k) = 0 := by
  obtain ⟨x, s, _, h⟩ := exists_frankWolfeOrbit f isCompact_singleton (mem_singleton_self a)
  refine ⟨x, s, h, fun k => ?_⟩
  have hx := mem_singleton_iff.mp (h.mem (convex_singleton _) k)
  have hs := mem_singleton_iff.mp (h.oracle k).mem
  exact ⟨hx, hs, by simp [frankWolfeGap, hx, hs]⟩

theorem linear_first_step {C : Set H} (hc : Convex ℝ C) (hC : IsCompact C)
    {a : H} (ha : a ∈ C) (u : H) :
    let f := fun y => ⟪u, y⟫
    HasFrankWolfeCurvature C f 0 ∧ ∃ x s, x 0 = a ∧ IsFrankWolfeOrbit C f x s ∧
      x 1 = s 0 ∧ x 1 ∈ minimizers f C ∧ frankWolfeGap f (x 1) (s 1) = 0 := by
  intro f
  have hf : ConvexOn ℝ C f := (innerSL ℝ u).toLinearMap.convexOn hc
  have hd : Differentiable ℝ f := (innerSL ℝ u).differentiable
  have hB := hasFrankWolfeCurvature_inner C u
  obtain ⟨x, s, hx, h⟩ := exists_frankWolfeOrbit f hC ha
  have hm := h.mem_minimizers_of_zero_curvature hf (fun y _ => hd y) hB (k := 1) zero_lt_one
  refine ⟨hB, x, s, hx, h, ?_, hm, ?_⟩
  · simpa [frankWolfeStep, frankWolfeStepSize] using h.update 0
  · exact (frankWolfeGap_eq_zero_iff hf hm.1 (hd _) (h.oracle 1)).mpr hm.2

theorem linear_start_index :
    HasFrankWolfeCurvature (Icc (0 : ℝ) 1) id 0 ∧ 0 ∈ minimizers id (Icc (0 : ℝ) 1) ∧
      ∃ x s, IsFrankWolfeOrbit (Icc (0 : ℝ) 1) id x s ∧ x 0 = 1 ∧
        ¬ id (x 0) - id 0 ≤ 2 * 0 / (0 + 2) ∧
        ¬ ∃ k, 1 / 2 ≤ k ∧ k < 1 ∧ frankWolfeGap id (x k) (s k) ≤ 12 * 0 / 1 := by
  have h₀ : (0 : ℝ) ∈ minimizers id (Icc 0 1) := ⟨by simp, fun _ hy => hy.1⟩
  obtain ⟨x, s, hx, h⟩ := exists_frankWolfeOrbit id isCompact_Icc
    (show (1 : ℝ) ∈ Icc 0 1 by simp)
  refine ⟨?_, h₀, x, s, h, hx, by norm_num [hx], ?_⟩
  · change HasFrankWolfeCurvature _ (fun x => x) 0
    simpa using hasFrankWolfeCurvature_inner (Icc 0 1) (1 : ℝ)
  · rintro ⟨k, _, hk, hg⟩
    have hf := (frankWolfeGap_certificate (convexOn_id (convex_Icc _ _)) h.initial
      differentiableAt_id (h.oracle 0) h₀).2
    rw [show k = 0 by omega] at hg
    norm_num [hx] at hf hg
    linarith only [hf, hg]

local notation "Q" => halfSquaredDist (0 : ℝ)

theorem quadratic_rates {x s : ℕ → ℝ} (h : IsFrankWolfeOrbit (Icc 0 1) Q x s) :
    HasFrankWolfeCurvature (Icc 0 1) Q 1 ∧ (∀ k, x k ∈ Icc (0 : ℝ) 1) ∧
      (∀ k, 0 ≤ Q (x k) - Q 0 ∧ Q (x k) - Q 0 ≤ frankWolfeGap Q (x k) (s k)) ∧
      (∀ k > 0, Q (x k) - Q 0 ≤ 2 / ((k : ℝ) + 2)) ∧
      ∀ N : ℕ, 2 ≤ N → ∃ k, N / 2 ≤ k ∧ k < N ∧ frankWolfeGap Q (x k) (s k) ≤ 12 / N := by
  have hc : ConvexOn ℝ (Icc 0 1) Q := by
    refine ConvexOn.subset (t := univ) ?_ (subset_univ _) (convex_Icc _ _)
    unfold halfSquaredDist
    simpa [Real.norm_eq_abs, sq_abs, div_eq_inv_mul] using
      even_two.convexOn_pow.smul (by norm_num : (0 : ℝ) ≤ 2⁻¹)
  have hd (z : ℝ) (_ : z ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ Q z :=
    (hasGradientAt_halfSquaredDist 0 z).differentiableAt
  have hL : LipschitzWith 1 (gradient Q) := by
    have hg : gradient Q = id := funext fun z => by
      rw [(hasGradientAt_halfSquaredDist 0 z).gradient, sub_zero, id_eq]
    rw [hg]
    exact LipschitzWith.id
  have hB : HasFrankWolfeCurvature (Icc 0 1) Q 1 := by
    simpa [Real.diam_Icc zero_le_one] using hasFrankWolfeCurvature_of_lipschitzOnWith hc.1
      isCompact_Icc.isBounded hd hL.lipschitzOnWith
  have hp : 0 ∈ minimizers Q (Icc 0 1) := by
    refine ⟨by simp, isMinOn_iff.mpr fun y _ => ?_⟩
    simp [halfSquaredDist]
    positivity
  refine ⟨hB, h.mem hc.1, fun k => ?_, fun k hk => ?_, fun N hN => ?_⟩
  · have hx := h.mem hc.1 k
    exact frankWolfeGap_certificate hc hx (hd _ hx) (h.oracle k) hp
  · simpa using h.objective_le hc hd hB hp.1 hk
  · simpa using h.exists_gap_le hc hd hB hN

theorem quadratic_delayed_tie (m : ℕ) :
    ∃ x s, IsFrankWolfeOrbit (Icc 0 1) Q x s ∧ x 0 = 0 ∧
      frankWolfeGap Q (x m) (s m) = 0 ∧
      frankWolfeGap Q (x (m + 1)) (s (m + 1)) = frankWolfeStepSize m ^ 2 := by
  let s (k : ℕ) := if k = m then (1 : ℝ) else 0
  let x : ℕ → ℝ := Nat.rec 0 fun k y => frankWolfeStep y (s k) (frankWolfeStepSize k)
  have hstep (k : ℕ) : x (k + 1) = frankWolfeStep (x k) (s k) (frankWolfeStepSize k) := rfl
  have hs (k : ℕ) : s k ∈ Icc (0 : ℝ) 1 := by simp [s, apply_ite]
  have hx (k : ℕ) : x k ∈ Icc (0 : ℝ) 1 := by
    induction k with
    | zero => simp [x]
    | succ k ih =>
      rw [hstep]
      exact frankWolfeStep_mem (convex_Icc _ _) ih (hs k) (frankWolfeStepSize_mem k)
  have hz (k : ℕ) (hk : k ≤ m) : x k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hstep, ih (by omega)]
      simp [frankWolfeStep, s, show k ≠ m by omega]
  have hg (k : ℕ) : gradient Q (x k) = x k := by
    rw [(hasGradientAt_halfSquaredDist 0 _).gradient, sub_zero]
  refine ⟨x, s, ⟨hx 0, ?_, hstep⟩, rfl, ?_, ?_⟩
  · intro k
    rw [hg]
    refine ⟨hs k, fun y hy => ?_⟩
    by_cases hk : k = m
    · simp [hz k hk.le]
    · rw [Real.inner_apply, Real.inner_apply]
      simpa [s, hk] using mul_nonneg (hx k).1 hy.1
  · rw [frankWolfeGap, hg, hz m le_rfl, inner_zero_left]
  · rw [frankWolfeGap, hg (m + 1), Real.inner_apply, hstep m, hz m le_rfl]
    simp [frankWolfeStep, s, sq]

theorem objective_bound_not_gap_bound :
    ∃ x s, IsFrankWolfeOrbit (Icc 0 1) Q x s ∧ HasFrankWolfeCurvature (Icc 0 1) Q 1 ∧
      Q (x 1) - Q 0 ≤ 2 / (1 + 2) ∧ 2 / (1 + 2) < frankWolfeGap Q (x 1) (s 1) := by
  obtain ⟨x, s, h, _, _, hg⟩ := quadratic_delayed_tie 0
  obtain ⟨hB, _, _, hobj, _⟩ := quadratic_rates h
  refine ⟨x, s, h, hB, ?_, ?_⟩
  · simpa using hobj 1 zero_lt_one
  · norm_num [frankWolfeStepSize] at hg
    norm_num [hg]

theorem best_gap_not_last :
    ∃ x s, IsFrankWolfeOrbit (Icc 0 1) Q x s ∧
      (∃ k, 4 / 2 ≤ k ∧ k < 4 ∧ frankWolfeGap Q (x k) (s k) = 0) ∧
      0 < frankWolfeGap Q (x 3) (s 3) := by
  obtain ⟨x, s, h, _, h₂, h₃⟩ := quadratic_delayed_tie 2
  refine ⟨x, s, h, ⟨2, le_rfl, by decide, h₂⟩, ?_⟩
  norm_num [frankWolfeStepSize] at h₃
  norm_num [h₃]

end Optimlib.Examples.FrankWolfe

#print axioms Optimlib.IsLinearMinOracle
#print axioms Optimlib.exists_linearMinOracle
#print axioms Optimlib.single_mem_probabilitySimplex
#print axioms Optimlib.isLinearMinOracle_single_iff
#print axioms Optimlib.exists_linearMinOracle_single
#print axioms Optimlib.frankWolfeStep
#print axioms Optimlib.frankWolfeStep_eq
#print axioms Optimlib.frankWolfeStep_mem
#print axioms Optimlib.frankWolfeGap
#print axioms Optimlib.frankWolfeGap_eq
#print axioms Optimlib.frankWolfeGap_nonneg
#print axioms Optimlib.sub_le_frankWolfeGap
#print axioms Optimlib.frankWolfeGap_certificate
#print axioms Optimlib.frankWolfeGap_eq_zero_iff
#print axioms Optimlib.frankWolfe_descent
#print axioms Optimlib.HasFrankWolfeCurvature
#print axioms Optimlib.hasFrankWolfeCurvature_of_lipschitzOnWith
#print axioms Optimlib.hasFrankWolfeCurvature_inner
#print axioms Optimlib.frankWolfeStepSize
#print axioms Optimlib.frankWolfeStepSize_mem
#print axioms Optimlib.IsFrankWolfeOrbit
#print axioms Optimlib.exists_frankWolfeOrbit
#print axioms Optimlib.IsFrankWolfeOrbit.mem
#print axioms Optimlib.IsFrankWolfeOrbit.descent
#print axioms Optimlib.IsFrankWolfeOrbit.objective_le
#print axioms Optimlib.IsFrankWolfeOrbit.mem_minimizers_of_zero_curvature
#print axioms Optimlib.IsFrankWolfeOrbit.exists_gap_le
#print axioms Optimlib.Examples.FrankWolfe.simplex_oracle_tie
#print axioms Optimlib.Examples.FrankWolfe.unbounded_no_oracle
#print axioms Optimlib.Examples.FrankWolfe.singleton
#print axioms Optimlib.Examples.FrankWolfe.linear_first_step
#print axioms Optimlib.Examples.FrankWolfe.linear_start_index
#print axioms Optimlib.Examples.FrankWolfe.quadratic_rates
#print axioms Optimlib.Examples.FrankWolfe.quadratic_delayed_tie
#print axioms Optimlib.Examples.FrankWolfe.objective_bound_not_gap_bound
#print axioms Optimlib.Examples.FrankWolfe.best_gap_not_last
