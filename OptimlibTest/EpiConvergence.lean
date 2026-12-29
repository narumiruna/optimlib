/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Epi-convergence and stability of minimization

Moving domains, infinite values, a strict outer inclusion, genuinely approximate
solutions, and minimizers that escape in the absence of a common level bound.
-/

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib.Examples.EpiConvergence

noncomputable section

/-- Locations of the moving singletons and a convenient positive null sequence. -/
def step (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)

theorem step_tendsto : Tendsto step atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- The singleton moves to zero, but no member of the sequence contains zero. -/
theorem moving_singleton :
    EpiConverges (fun n => convexIndicator {step n}) (convexIndicator {(0 : ℝ)}) ∧
    ¬ Tendsto (fun n => convexIndicator {step n} 0) atTop (𝓝 (convexIndicator {(0 : ℝ)} 0)) := by
  have hmem (a : ℝ) (p : ℝ × ℝ) : p ∈ realEpigraph (convexIndicator {a}) ↔
      p.1 = a ∧ 0 ≤ p.2 := by
    by_cases h : p.1 = a <;> simp [mem_realEpigraph, h]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨φ, hφ, q, hq, ht⟩
    exact (hmem _ _).mpr ⟨tendsto_nhds_unique_of_forall ht.fst_nhds
      (step_tendsto.comp hφ.tendsto_atTop) (fun n => ((hmem _ _).mp (hq n)).1),
      ge_of_tendsto ht.snd_nhds (.of_forall fun n => ((hmem _ _).mp (hq n)).2)⟩
  · rintro ⟨x, t⟩ hp
    obtain ⟨hx, ht⟩ := (hmem _ _).mp hp
    change x = 0 at hx
    subst x
    exact ⟨fun n => (step n, t), .of_forall fun n => (hmem _ _).mpr ⟨rfl, ht⟩,
      step_tendsto.prodMk_nhds tendsto_const_nhds⟩
  · intro h
    have he (n : ℕ) : convexIndicator {step n} 0 = ⊤ :=
      convexIndicator_of_notMem (show 0 ∉ ({step n} : Set ℝ) from
        (show 0 < step n by unfold step; positivity).ne)
    have := tendsto_nhds_unique_of_forall h tendsto_const_nhds he
    simp at this

/-- Neither infinite value qualifies as a minimum, including the infeasible indicator problem. -/
theorem infinite_no_minimizers :
    (⨅ x : ℝ, (x : EReal) + convexIndicator ∅ x) = ⊤ ∧
    argmin (fun x : ℝ => (x : EReal) + convexIndicator ∅ x) = ∅ ∧
    argmin (fun _ : ℝ => ⊥) = ∅ := by
  rw [iInf_add_convexIndicator, argmin_add_convexIndicator]
  simp [minimizers, argmin]

/-- The limit has no lowest real epigraph height, yet a full recovery sequence exists. -/
theorem recovery_at_bot :
    EpiConverges (fun n x => ↑(x - n : ℝ)) (fun _ => ⊥) ∧
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧
      Tendsto (fun n => (↑(u n - n : ℝ) : EReal)) atTop (𝓝 ⊥) := by
  have he : EpiConverges (fun n x => ↑(x - n : ℝ)) (fun _ => ⊥) := by
    refine ⟨fun _ _ => mem_realEpigraph.mpr bot_le,
      fun p _ => ⟨fun _ => p, ?_, tendsto_const_nhds⟩⟩
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (p.1 - p.2)] with n hn
    exact EReal.coe_le_coe (sub_le_comm.mp hn.le)
  exact ⟨he, he.recovery 0⟩

/-- The restriction of `x/(n+1)` to the fixed interval `[-1,1]`. -/
def tilt (n : ℕ) (x : ℝ) : EReal := ↑(x / (n + 1 : ℝ)) + convexIndicator (Icc (-1) 1) x

theorem tilt_proper (n : ℕ) : IsProperFunction (tilt n) := by
  refine ⟨fun x => ?_, 0, ?_⟩
  · by_cases hx : x ∈ Icc (-1 : ℝ) 1 <;> simp [tilt, hx]
  · norm_num [mem_effectiveDomain, tilt]

theorem tilt_lsc (n : ℕ) : LowerSemicontinuous (tilt n) := by
  have he : realEpigraph (tilt n) =
      {p : ℝ × ℝ | p.1 ∈ Icc (-1 : ℝ) 1} ∩ {p | p.1 / (n + 1 : ℝ) ≤ p.2} := by
    ext p
    by_cases hx : p.1 ∈ Icc (-1 : ℝ) 1 <;> simp [mem_realEpigraph, tilt, hx, -mem_Icc]
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, he]
  exact (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_le (continuous_fst.div_const _) continuous_snd)

theorem tilt_levelBounded : EventuallyLevelBounded tilt := by
  intro b
  refine ⟨_, Metric.isBounded_Icc (-1 : ℝ) 1, .of_forall fun n x hx => ?_⟩
  by_contra h
  simp [tilt, h] at hx

theorem tilt_epi : EpiConverges tilt (convexIndicator (Icc (-1 : ℝ) 1)) := by
  have hdiv {x : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) :
      Tendsto (fun n => (↑(u n / (n + 1 : ℝ)) : EReal)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    simpa using EReal.tendsto_coe.mpr (hu.div_atTop ht)
  apply epiConverges_iff.mpr
  constructor
  · intro x u hu
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [convexIndicator_of_mem hx]
      refine (hdiv hu).liminf_eq.ge.trans (liminf_le_liminf (.of_forall fun n => ?_))
      by_cases hn : u n ∈ Icc (-1 : ℝ) 1 <;> simp [tilt, hn]
    · refine le_liminf_of_le (h := ?_)
      filter_upwards [hu.eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds hx)] with n hn
      simp [tilt, show u n ∉ Icc (-1 : ℝ) 1 from hn]
  · intro x
    refine ⟨fun _ => x, tendsto_const_nhds, ?_⟩
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · simpa [tilt, hx] using (hdiv (tendsto_const_nhds (x := x))).limsup_eq.le
    · simp [hx]

theorem tilt_argmin (n : ℕ) : argmin (tilt n) = {(-1 : ℝ)} := by
  unfold tilt
  rw [argmin_add_convexIndicator]
  have hpos : 0 < (n : ℝ) + 1 := by positivity
  have hm : (-1 : ℝ) ∈ minimizers (fun x => x / (n + 1 : ℝ)) (Icc (-1) 1) :=
    ⟨by norm_num, fun _ hy => (div_le_div_iff_of_pos_right hpos).mpr hy.1⟩
  ext x
  rw [mem_singleton_iff]
  refine ⟨fun hx => ?_, by rintro rfl; exact hm⟩
  exact le_antisymm ((div_le_div_iff_of_pos_right hpos).mp (hx.2 hm.1)) hx.1.1

theorem flat_argmin :
    argmin (convexIndicator (Icc (-1 : ℝ) 1)) = Icc (-1 : ℝ) 1 := by
  simpa [minimizers, isMinOn_iff, -mem_Icc] using
    argmin_add_convexIndicator (fun _ : ℝ => (0 : ℝ)) (Icc (-1) 1)

theorem tilt_outer : outerLimit (fun n => argmin (tilt n)) = {(-1 : ℝ)} := by
  ext x
  simp only [tilt_argmin, mem_singleton_iff]
  constructor
  · rintro ⟨φ, _, u, hu, ht⟩
    exact tendsto_nhds_unique_of_forall ht tendsto_const_nhds hu
  · rintro rfl
    exact ⟨id, strictMono_id, fun _ => -1, fun _ => rfl, tendsto_const_nhds⟩

/-- The hypotheses of Theorem 7.33 hold, but the outer inclusion is strict. -/
theorem tilt_strict_outer :
    Tendsto (fun n => ⨅ x, tilt n x) atTop (𝓝 0) ∧
    outerLimit (fun n => argmin (tilt n)) ⊂ argmin (convexIndicator (Icc (-1 : ℝ) 1)) ∧
    ¬ PKConverges (fun n => argmin (tilt n)) (argmin (convexIndicator (Icc (-1 : ℝ) 1))) := by
  have hp : IsProperFunction (convexIndicator (Icc (-1 : ℝ) 1)) :=
    isProperFunction_convexIndicator_iff.mpr ⟨0, by norm_num⟩
  obtain ⟨hv, _, _, _, _, _, hsub⟩ := tilt_epi.minimization tilt_proper tilt_lsc hp
    tilt_epi.lowerSemicontinuous tilt_levelBounded
  have hm : (0 : ℝ) ∈ argmin (convexIndicator (Icc (-1 : ℝ) 1)) := by rw [flat_argmin]; norm_num
  have hn : (0 : ℝ) ∉ outerLimit (fun n => argmin (tilt n)) := by rw [tilt_outer]; norm_num
  refine ⟨?_, (ssubset_iff_of_subset hsub).mpr ⟨0, hm, hn⟩, fun h => hn (h.outerLimit_eq.symm ▸ hm)⟩
  rw [← hm.2.2] at hv
  norm_num at hv
  exact hv

/-- A continuous, finite limiting objective. -/
def square (x : ℝ) : EReal := ↑(x ^ 2)

theorem square_proper : IsProperFunction square :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

theorem square_lsc : LowerSemicontinuous square :=
  (EReal.continuous_coe_iff.mpr (continuous_id.pow 2)).lowerSemicontinuous

/-- The same joint lower limit works along every prescribed sequence of shifts. -/
theorem shifted_square_epi {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0)) :
    EpiConverges (fun n x => square (x - t n)) square := by
  have hj (x : ℝ) :
      liminf (fun p : ℝ × ℝ => square (p.2 - p.1)) (𝓝 0 ×ˢ 𝓝 x) = square x := by
    have hp : Tendsto (fun p : ℝ × ℝ => p.2 - p.1) (𝓝 0 ×ˢ 𝓝 x) (𝓝 (x - 0)) :=
      tendsto_snd.sub tendsto_fst
    rw [sub_zero] at hp
    exact (EReal.tendsto_coe.mpr (hp.pow 2)).liminf_eq
  have he := epiConverges_jointLiminf_iff (fun a x => square (x - a)) ht
  simp only [hj] at he
  refine he.mpr fun x => ⟨fun n => x + t n, ?_, ?_⟩
  · simpa using ht.const_add x
  · simp

theorem square_value : (⨅ x, square x) = 0 := by
  refine le_antisymm ?_ (le_iInf fun x => EReal.coe_nonneg.mpr (sq_nonneg x))
  exact (iInf_le square 0).trans (by simp [square])

theorem square_argmin : argmin square = {(0 : ℝ)} := by
  ext x
  rw [mem_argmin_iff, square_value]
  simp [square, -EReal.coe_pow]

theorem square_levelBounded : EventuallyLevelBounded (fun _ => square) := by
  intro a
  refine ⟨_, Metric.isBounded_Icc (-a - 1) (a + 1), .of_forall fun _ x hx => ?_⟩
  have h : x ^ 2 ≤ a := EReal.coe_le_coe_iff.mp hx
  exact ⟨by nlinarith [sq_nonneg (x + 1)], by nlinarith [sq_nonneg (x - 1)]⟩

/-- The first iterate may be arbitrary. Every subsequent iterate uses the full tolerance. -/
def trial (n : ℕ) : ℝ := if n = 0 then 10 else step n

theorem approximate_not_exact :
    (∀ n, trial n ∉ argmin square) ∧
    ¬ square (trial 0) ≤ (⨅ x, square x) + ((step 0 ^ 2 : ℝ) : EReal) ∧
    Bornology.IsBounded (range trial) ∧ Tendsto trial atTop (𝓝 0) := by
  have he : EpiConverges (fun _ => square) square := by
    simpa using shifted_square_epi (tendsto_const_nhds (x := (0 : ℝ)))
  have hu : ∀ᶠ n in atTop, square (trial n) ≤ (⨅ x, square x) + ((step n ^ 2 : ℝ) : EReal) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [square_value]
    simp [trial, hn.ne', square]
  have hε : Tendsto (fun n => step n ^ 2) atTop (𝓝 0) := by simpa using step_tendsto.pow 2
  obtain ⟨hb, _, ht⟩ := he.approximateMinimizers (fun _ => square_proper) (fun _ => square_lsc)
    square_proper square_lsc square_levelBounded (fun n => sq_nonneg (step n)) hε hu
  refine ⟨fun n => ?_, ?_, hb, ht 0 square_argmin⟩
  · have hp : 0 < step n := by unfold step; positivity
    rw [square_argmin]
    by_cases hn : n = 0 <;> simp [trial, hn, hp.ne']
  · rw [square_value, zero_add, square, EReal.coe_le_coe_iff]
    norm_num [trial, step]

/-- The moving second well has depth `-1`, below the minimum of the limiting square. -/
def well (n : ℕ) (x : ℝ) : EReal := ↑(min (x ^ 2) ((x - n) ^ 2 - 1))

theorem well_proper (n : ℕ) : IsProperFunction (well n) :=
  ⟨fun _ => EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

theorem well_lsc (n : ℕ) : LowerSemicontinuous (well n) := by
  apply Continuous.lowerSemicontinuous
  unfold well
  apply EReal.continuous_coe_iff.mpr
  fun_prop

/-- Along every convergent sequence the moving well eventually has no effect. -/
theorem well_along {x : ℝ} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n => well n (u n)) atTop (𝓝 (square x)) := by
  apply (EReal.tendsto_coe.mpr (hu.pow 2)).congr'
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hu.eventually_lt_const (lt_add_one x), hn.eventually_gt_atTop (2 * (x + 1) + 1),
    hn.eventually_gt_atTop 1] with n hx hnx hn1
  have hm : u n ^ 2 ≤ (u n - n) ^ 2 - 1 := by
    have h : 0 ≤ (n : ℝ) - 2 * u n - 1 := by linarith
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) h]
  rw [well, min_eq_left hm]

theorem well_epi : EpiConverges well square :=
  epiConverges_iff.mpr ⟨fun _ _ hu => (well_along hu).liminf_eq.ge,
    fun x => ⟨fun _ => x, tendsto_const_nhds, (well_along tendsto_const_nhds).limsup_eq.le⟩⟩

theorem well_value (n : ℕ) : (⨅ x, well n x) = ((-1 : ℝ) : EReal) := by
  refine le_antisymm ((iInf_le (well n) (n : ℝ)).trans ?_) (le_iInf fun x => ?_)
  · exact EReal.coe_le_coe (min_le_of_right_le (by simp))
  · exact EReal.coe_le_coe (le_min (by nlinarith [sq_nonneg x]) (by nlinarith [sq_nonneg (x - n)]))

theorem well_argmin (n : ℕ) : argmin (well n) = {(n : ℝ)} := by
  ext x
  rw [(well_proper n).mem_argmin_iff, well_value, mem_singleton_iff]
  constructor
  · intro hx
    by_contra h
    have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    exact (EReal.coe_lt_coe (lt_min (by nlinarith [sq_nonneg x]) (by linarith))).not_ge hx
  · rintro rfl
    exact EReal.coe_le_coe (min_le_of_right_le (by simp))

/-- All properness and semicontinuity conditions hold. The minimizers `n` escape,
so there is no common level bound and the optimal values do not converge to the new one. -/
theorem escaping_minima :
    EpiConverges well square ∧ (∀ n, IsProperFunction (well n) ∧ LowerSemicontinuous (well n)) ∧
    IsProperFunction square ∧ LowerSemicontinuous square ∧
    (∀ n, argmin (well n) = {(n : ℝ)}) ∧ Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop ∧
    ¬ EventuallyLevelBounded well ∧
    ¬ Tendsto (fun n => ⨅ x, well n x) atTop (𝓝 (⨅ x, square x)) := by
  have hfail : ¬ Tendsto (fun n => ⨅ x, well n x) atTop (𝓝 (⨅ x, square x)) := by
    intro h
    have := tendsto_nhds_unique_of_forall h tendsto_const_nhds well_value
    rw [square_value, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at this
    norm_num at this
  exact ⟨well_epi, fun n => ⟨well_proper n, well_lsc n⟩, square_proper, square_lsc, well_argmin,
    tendsto_natCast_atTop_atTop, fun hb => hfail (well_epi.tendsto_iInf hb), hfail⟩

end

end Optimlib.Examples.EpiConvergence

#print axioms Optimlib.EpiConverges
#print axioms Optimlib.EpiConverges.lowerSemicontinuous
#print axioms Optimlib.EpiConverges.le_liminf_subseq
#print axioms Optimlib.EpiConverges.le_liminf
#print axioms Optimlib.EpiConverges.recovery
#print axioms Optimlib.epiConverges_iff
#print axioms Optimlib.epiConverges_jointLiminf_iff
#print axioms Optimlib.argmin
#print axioms Optimlib.mem_argmin_iff
#print axioms Optimlib.IsProperFunction.mem_argmin_iff
#print axioms Optimlib.iInf_add_convexIndicator
#print axioms Optimlib.argmin_add_convexIndicator
#print axioms Optimlib.EventuallyLevelBounded
#print axioms Optimlib.EpiConverges.limsup_iInf_le
#print axioms Optimlib.EpiConverges.outerLimit_argmin_subset
#print axioms Optimlib.EpiConverges.tendsto_iInf
#print axioms Optimlib.EpiConverges.minimization
#print axioms Optimlib.EpiConverges.approximateMinimizers
#print axioms Optimlib.Examples.EpiConvergence.step
#print axioms Optimlib.Examples.EpiConvergence.step_tendsto
#print axioms Optimlib.Examples.EpiConvergence.moving_singleton
#print axioms Optimlib.Examples.EpiConvergence.infinite_no_minimizers
#print axioms Optimlib.Examples.EpiConvergence.recovery_at_bot
#print axioms Optimlib.Examples.EpiConvergence.tilt
#print axioms Optimlib.Examples.EpiConvergence.tilt_proper
#print axioms Optimlib.Examples.EpiConvergence.tilt_lsc
#print axioms Optimlib.Examples.EpiConvergence.tilt_levelBounded
#print axioms Optimlib.Examples.EpiConvergence.tilt_epi
#print axioms Optimlib.Examples.EpiConvergence.tilt_argmin
#print axioms Optimlib.Examples.EpiConvergence.flat_argmin
#print axioms Optimlib.Examples.EpiConvergence.tilt_outer
#print axioms Optimlib.Examples.EpiConvergence.tilt_strict_outer
#print axioms Optimlib.Examples.EpiConvergence.square
#print axioms Optimlib.Examples.EpiConvergence.square_proper
#print axioms Optimlib.Examples.EpiConvergence.square_lsc
#print axioms Optimlib.Examples.EpiConvergence.shifted_square_epi
#print axioms Optimlib.Examples.EpiConvergence.square_value
#print axioms Optimlib.Examples.EpiConvergence.square_argmin
#print axioms Optimlib.Examples.EpiConvergence.square_levelBounded
#print axioms Optimlib.Examples.EpiConvergence.trial
#print axioms Optimlib.Examples.EpiConvergence.approximate_not_exact
#print axioms Optimlib.Examples.EpiConvergence.well
#print axioms Optimlib.Examples.EpiConvergence.well_proper
#print axioms Optimlib.Examples.EpiConvergence.well_lsc
#print axioms Optimlib.Examples.EpiConvergence.well_along
#print axioms Optimlib.Examples.EpiConvergence.well_epi
#print axioms Optimlib.Examples.EpiConvergence.well_value
#print axioms Optimlib.Examples.EpiConvergence.well_argmin
#print axioms Optimlib.Examples.EpiConvergence.escaping_minima
