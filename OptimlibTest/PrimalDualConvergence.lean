import Optimlib

set_option autoImplicit false

open Set Filter
open scoped NNReal Topology

namespace Optimlib.Examples.PrimalDualConvergence

local notation "D" => convexIndicator {(0 : ℝ)}
local notation "Z" => (fun _ : ℝ => (0 : EReal))
local notation "I" => ContinuousLinearMap.id ℝ ℝ
local notation "E" => EuclideanSpace ℝ (Fin 2)

private theorem conjugate : fenchelConjugate D = Z := by
  funext y
  simp [fenchelConjugate_convexIndicator, supportFunction]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private theorem data {h : H → ℝ} {L : ℝ≥0} (hc : ConvexOn ℝ univ h) (hd : Differentiable ℝ h)
    (hl : LipschitzWith L (gradient h)) : IsPrimalDualProblem (fun _ => 0) D h L := by
  refine ⟨isProperFunction_zero H, convex_realEpigraph_zero H, lowerSemicontinuous_const,
    by simp, convex_realEpigraph_convexIndicator (convex_singleton _), ?_, hc, hd, hl⟩
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph, realEpigraph_convexIndicator]
  exact isClosed_singleton.prod isClosed_Ici

theorem zero_map_between_thresholds :
    let x := fun n : ℕ => (-1 / 2 : ℝ) ^ n
    let y := fun _ : ℕ => (1 : ℝ)
    IsPrimalDualOrbit Z D (halfSquaredDist 0) 0 (3 / 2) 1 x y ∧
      (1 / 2 : ℝ) < (3 / 2 : ℝ)⁻¹ ∧ (3 / 2 : ℝ)⁻¹ < 1 ∧
      Tendsto (fun n => (x n, y n)) atTop (𝓝 (0, 1)) := by
  intro x y
  have hd : IsPrimalDualProblem Z D (halfSquaredDist 0) 1 := by
    apply data
    · unfold halfSquaredDist
      simpa only [sub_zero] using
        (convex_realEpigraph_coe_iff.mp (isLegendre_halfNormSq ℝ).convex)
    · exact fun z => (hasGradientAt_halfSquaredDist _ z).differentiableAt
    · rw [show gradient (halfSquaredDist (0 : ℝ)) = id by
        funext z; rw [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero]; rfl]
      exact LipschitzWith.id
  have he (u v p q : ℝ) : IsPrimalDualStep Z D (halfSquaredDist 0) 0 (3 / 2) 1 u v p q ↔
      p = -1 / 2 * u ∧ q = v := by
    rw [isPrimalDualStep_zero_map_iff, proximalGradientStep, prox_zero (by norm_num),
      (hasGradientAt_halfSquaredDist _ _).gradient, conjugate, prox_zero zero_lt_one]
    simp only [sub_zero, smul_eq_mul]
    ring_nf
  have hs : IsPrimalDualOrbit Z D (halfSquaredDist 0) 0 (3 / 2) 1 x y := by
    intro n
    rw [he]
    simp [x, y, pow_succ']
  have hfix (a b : ℝ) : IsPrimalDualStep Z D (halfSquaredDist 0) 0 (3 / 2) 1 a b a b ↔
      IsFenchelSaddle Z D (halfSquaredDist 0) 0 a b :=
    isPrimalDualStep_self_iff hd.proper_f hd.convex_f hd.closed_f hd.proper_g hd.convex_g
      hd.closed_g hd.convex_h hd.differentiable_h (by norm_num) zero_lt_one
  obtain ⟨p, q, hpq, ht⟩ := hs.tendsto hd (by norm_num) zero_lt_one (by norm_num)
    ⟨0, 1, (hfix 0 1).mp (by simp [he])⟩
  have hp := ((he p q p q).mp ((hfix p q).mpr hpq)).1
  have hq : q = 1 := tendsto_nhds_unique ht.snd_nhds tendsto_const_nhds
  rw [show p = 0 by linarith, hq] at ht
  exact ⟨hs, by norm_num, by norm_num, ht⟩

private noncomputable def run (A : H →L[ℝ] ℝ) (τ : ℝ) (z : H × ℝ) (n : ℕ) : H × ℝ :=
  (fun w : H × ℝ =>
    let p := w.1 - τ • A.adjoint w.2
    (p, w.2 + A ((2 : ℝ) • p - w.1)))^[n] z

private theorem run_orbit (A : H →L[ℝ] ℝ) {τ : ℝ} (hτ : 0 < τ) (z : H × ℝ) :
    IsPrimalDualOrbit (fun _ => 0) D (fun _ => 0) A τ 1
      (fun n => (run A τ z n).1) (fun n => (run A τ z n).2) := by
  intro n
  rw [isPrimalDualStep_zero_iff, prox_zero hτ, conjugate, prox_zero zero_lt_one, one_smul]
  simp [run, Function.iterate_succ_apply']

theorem rectangular :
    let A : E →L[ℝ] ℝ := EuclideanSpace.proj 0
    let z := run A (1 / 4) (!₂[2, 1], 0)
    z 1 = (!₂[2, 1], 2) ∧
      Tendsto (fun n => z (n + 1) - z n) atTop (𝓝 0) ∧
      ∃ p q, IsFenchelSaddle (fun _ => 0) D (fun _ => 0) A p q ∧ Tendsto z atTop (𝓝 (p, q)) := by
  intro A z
  have hd : IsPrimalDualProblem (fun _ : E => 0) D (fun _ => 0) 0 := by
    apply data (convexOn_const _ convex_univ) (differentiable_const _)
    exact (LipschitzWith.zero_iff _).mpr fun x y =>
      (gradient_const x 0).trans (gradient_const y 0).symm
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact PiLp.norm_apply_le x 0
  have hlt : ((0 : ℝ≥0) : ℝ) / 2 < (1 / 4 : ℝ)⁻¹ - 1 * ‖A‖ ^ 2 := by
    norm_num
    nlinarith [norm_nonneg A]
  have ha : IsFenchelSaddle (fun _ => 0) D (fun _ => 0) A 0 0 := by
    simp [IsFenchelSaddle, mem_effectiveDomain, saddleValue, conjugate]
  have hs := run_orbit A (τ := 1 / 4) (by norm_num) (!₂[2, 1], 0)
  exact ⟨by norm_num [z, run, A], hs.tendsto_increment hd (by norm_num) zero_lt_one hlt ha,
    hs.tendsto hd (by norm_num) zero_lt_one hlt ⟨0, 0, ha⟩⟩

theorem divergent :
    let z := run I 2 (1, 0)
    z 0 = (1, 0) ∧ IsPrimalDualOrbit Z D (fun _ => 0) I 2 1 (fun n => (z n).1) (fun n => (z n).2) ∧
      IsFenchelSaddle Z D (fun _ => 0) I 0 0 ∧ (2 : ℝ)⁻¹ - 1 * ‖I‖ ^ 2 < 0 ∧
      Tendsto (fun n => ‖z n‖) atTop atTop ∧ ∀ p, ¬ Tendsto z atTop (𝓝 p) := by
  intro z
  have hs := run_orbit I (τ := 2) (by norm_num) (1, 0)
  have he (n : ℕ) : z (n + 1) = ((z n).1 - 2 * (z n).2, (z n).1 - 3 * (z n).2) := by
    have h := (isPrimalDualStep_zero_iff.mp (hs n))
    rw [conjugate, prox_zero (by norm_num), prox_zero zero_lt_one,
      ContinuousLinearMap.adjoint_id] at h
    change (z (n + 1)).1 = (z n).1 - 2 * (z n).2 ∧
      (z (n + 1)).2 = (z n).2 + 1 * (2 * (z (n + 1)).1 - (z n).1) at h
    exact Prod.ext h.1 (by dsimp; rw [h.2, h.1]; ring)
  have hg (n : ℕ) :
      (0 ≤ (z (n + 1)).1 ∧ (z (n + 1)).1 ≤ (z (n + 1)).2 ∧ 2 ^ n ≤ (z (n + 1)).2) ∨
      ((z (n + 1)).1 ≤ 0 ∧ (z (n + 1)).2 ≤ (z (n + 1)).1 ∧ (z (n + 1)).2 ≤ -(2 ^ n)) := by
    induction n with
    | zero => rw [he, show z 0 = (1, 0) from rfl]; norm_num
    | succ n ih =>
      rw [he (n + 1), pow_succ]
      rcases ih with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
      · right; dsimp; refine ⟨?_, ?_, ?_⟩ <;> linarith
      · left; dsimp; refine ⟨?_, ?_, ?_⟩ <;> linarith
  have ht : Tendsto (fun n => ‖z n‖) atTop atTop := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt (r := (2 : ℝ))
      (by norm_num))
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    apply le_max_of_le_right
    rcases hg n with h | h
    · exact h.2.2.trans (le_abs_self _)
    exact le_trans (by linarith only [h.2.2]) (neg_le_abs _)
  exact ⟨rfl, hs, by simp [IsFenchelSaddle, saddleValue, mem_effectiveDomain, conjugate],
    by norm_num, ht, fun p h => not_tendsto_nhds_of_tendsto_atTop ht ‖p‖ h.norm⟩

end Optimlib.Examples.PrimalDualConvergence

#print axioms Optimlib.primalDualEnergy
#print axioms Optimlib.primalDualEnergy_le
#print axioms Optimlib.primalDualEnergy_lower_bound
#print axioms Optimlib.primalDualEnergy_nonneg
#print axioms Optimlib.IsPrimalDualProblem
#print axioms Optimlib.IsPrimalDualStep.mem
#print axioms Optimlib.IsPrimalDualStep.linearized_le
#print axioms Optimlib.IsPrimalDualStep.decrease
#print axioms Optimlib.IsPrimalDualOrbit.energy_antitone
#print axioms Optimlib.IsPrimalDualOrbit.tendsto_increment
#print axioms Optimlib.IsPrimalDualOrbit.tendsto
#print axioms Optimlib.Examples.PrimalDualConvergence.zero_map_between_thresholds
#print axioms Optimlib.Examples.PrimalDualConvergence.rectangular
#print axioms Optimlib.Examples.PrimalDualConvergence.divergent
