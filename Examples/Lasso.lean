import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.Lasso

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r t : ℝ}

noncomputable def screeningScore (r : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  let y := lassoScaledResidual B b r w
  let c := B (EuclideanSpace.single j 1)
  |⟪c, y⟫| + ‖c‖ * Real.sqrt (2 * lassoGap B b r w y)

theorem screening_certificate (hr : 0 < r) (w : EuclideanSpace ℝ ι) :
    let y := lassoScaledResidual B b r w
    VectorNorm.linfty ι (B.adjoint y) ≤ r ∧
      fenchelGap (lassoPenalty r) (lassoLoss b) B.toLinearMap w y = ↑(lassoGap B b r w y) ∧
      ∀ p, IsMinOn (lassoObjective B b r) univ p →
        lassoObjective B b r w - lassoObjective B b r p ≤ lassoGap B b r w y ∧
        ∀ j, screeningScore B b r w j < r → p j = 0 := by
  intro y
  have hy := lassoScaledResidual_feasible B b hr w
  refine ⟨hy, lasso_gap_eq B b hr w hy, fun p hp => ⟨?_, fun j hs =>
    lasso_gap_safe B b hr w hy j hs hp⟩⟩
  have h : 0 ≤ lassoGap B b r p y :=
    le_trans (by positivity) (quadratic_le_lassoGap B b hr p hy)
  unfold lassoGap at h ⊢
  linarith only [h]

theorem proximalGradient {x : ℕ → EuclideanSpace ℝ ι} (hr : 0 < r) (ht : 0 < t)
    (hLt : ‖B‖ ^ 2 * t ≤ 1)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k)) :
    let P := lassoObjective B b r
    ∃ p, IsMinOn P univ p ∧ Tendsto x atTop (𝓝 p) ∧
      (∀ k, let y := lassoScaledResidual B b r (x k)
        VectorNorm.linfty ι (B.adjoint y) ≤ r ∧ P (x k) - P p ≤ lassoGap B b r (x k) y ∧
          ∀ j, screeningScore B b r (x k) j < r → ∀ q, IsMinOn P univ q → q j = 0) ∧
      ((∀ j, p j = 0 → |B.adjoint (B p - b) j| < r) →
        (∀ᶠ k in atTop, Function.support (x k).ofLp = Function.support p.ofLp ∧
          ∀ j, Real.sign (x k j) = Real.sign (p j)) ∧
        (LinearIndepOn ℝ (fun j => B (EuclideanSpace.single j 1)) {j | p j ≠ 0} →
          ∃ α > 0, ∃ N ≥ 1, let ρ := (1 + α * t / 4)⁻¹
            ρ ∈ Ioo (0 : ℝ) 1 ∧ ∀ n : ℕ,
              P (x (N + n)) - P p ≤ ρ ^ n * (P (x N) - P p) ∧
              dist (x (N + n)) p ≤ Real.sqrt ρ ^ n * Real.sqrt (2 * (P (x N) - P p) / α))) := by
  intro P
  obtain ⟨p, hp, hx⟩ := lasso_proximalGradient_tendsto B b hr ht hLt hstep
  refine ⟨p, hp, hx, fun k => ?_, fun hs => ?_⟩
  · obtain ⟨hy, _, h⟩ := screening_certificate B b hr (x k)
    exact ⟨hy, (h p hp).1, fun j hs q hq => (h q hq).2 j hs⟩
  · have hid := lasso_identifies B b hr ht hstep hp hx hs
    refine ⟨hid.mono fun _ hk => ⟨support_eq_of_mem_lassoManifold hk, hk⟩, fun hi => ?_⟩
    have hzero := hid.mono fun _ hk j => (zero_iff_of_mem_lassoManifold hk j).mpr
    obtain ⟨α, hα, N, hN, hrate⟩ := lasso_identified_rate B b hr ht hLt hp
      ((lasso_active_columns_iff B p).mp hi) hstep hzero
    exact ⟨α, hα, N, hN, identifiedFactor_mem_Ioo hα ht, hrate⟩

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem linfty_eq (w : Plane) (h : |w 1| ≤ |w 0|) :
    VectorNorm.linfty (Fin 2) w = |w 0| := by
  change ‖w.ofLp‖ = |w 0|
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_
  · intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact le_rfl
    · exact h
  · simpa only [Real.norm_eq_abs] using norm_le_pi_norm w.ofLp 0

theorem screen_before_optimality :
    let B := ContinuousLinearMap.id ℝ Plane
    let b : Plane := !₂[2, 1 / 4]
    let w : Plane := !₂[1 / 2, 1 / 4]
    let y := lassoScaledResidual B b 1 w
    let P := lassoObjective B b 1
    y = !₂[-1, 0] ∧ lassoGap B b 1 w y = 3 / 8 ∧ screeningScore B b 1 w 1 < 1 ∧
      w 1 ≠ 0 ∧ ¬ IsMinOn P univ w ∧ ∀ p, IsMinOn P univ p → p 1 = 0 := by
  intro B b w y P
  have hnorm : VectorNorm.linfty (Fin 2) (B.adjoint (B w - b)) = 3 / 2 := by
    rw [linfty_eq] <;> norm_num [B, ContinuousLinearMap.adjoint_id, w, b]
  have hy : y = !₂[-1, 0] := by
    dsimp only [y]
    rw [lassoScaledResidual, hnorm]
    ext j
    fin_cases j <;> norm_num [B, w, b, max_def]
  have h₁ : VectorNorm.l1 (Fin 2) w = 3 / 4 := by
    change (∑ j, |w j|) = 3 / 4
    norm_num [w, Fin.sum_univ_two]
  have hg : lassoGap B b 1 w y = 3 / 8 := by
    rw [lassoGap, lassoObjective, hy, h₁]
    norm_num [B, w, b, EuclideanSpace.norm_sq_eq, PiLp.inner_apply, Real.inner_apply,
      Fin.sum_univ_two, Real.norm_eq_abs]
  have hs : screeningScore B b 1 w 1 < 1 := by
    dsimp only [screeningScore]
    dsimp only [y] at hy
    rw [hg, hy]
    have hlt : Real.sqrt (2 * (3 / 8)) < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by norm_num)
    simpa [B, EuclideanSpace.inner_single_left, EuclideanSpace.single, PiLp.norm_single] using hlt
  have hsafe (p : Plane) (hp : IsMinOn P univ p) : p 1 = 0 :=
    ((screening_certificate B b zero_lt_one w).2.2 p hp).2 1 hs
  have hw : w 1 ≠ 0 := by norm_num [w]
  exact ⟨hy, hg, hs, hw, fun hp => hw (hsafe w hp), hsafe⟩

theorem equality_not_safe :
    let B := ContinuousLinearMap.id ℝ Plane
    let b : Plane := !₂[2, 1 / 4]
    let p : Plane := !₂[1, 0]
    let y := lassoScaledResidual B b 1 p
    let P := lassoObjective B b 1
    IsMinOn P univ p ∧ lassoGap B b 1 p y = 0 ∧ screeningScore B b 1 p 0 = 1 ∧ p 0 ≠ 0 ∧
      ¬ (screeningScore B b 1 p 0 ≤ 1 → ∀ q, IsMinOn P univ q → q 0 = 0) := by
  intro B b p y P
  have hp : IsMinOn P univ p := by
    rw [lasso_minimizer_iff B b zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
    intro j
    fin_cases j <;> norm_num [B, ContinuousLinearMap.adjoint_id, p, b]
  have hnorm : VectorNorm.linfty (Fin 2) (B.adjoint (B p - b)) = 1 := by
    rw [linfty_eq] <;> norm_num [B, ContinuousLinearMap.adjoint_id, p, b]
  have hy : y = B p - b := by
    dsimp only [y]
    rw [lassoScaledResidual, hnorm]
    simp
  have hg : lassoGap B b 1 p y = 0 := by
    have hd := lasso_dual_eq_objective B b zero_lt_one hp
    rw [lasso_dual_eq B b zero_lt_one, ite_eq_left hnorm.le, EReal.coe_eq_coe_iff] at hd
    rw [lassoGap, hy, ← hd, neg_add_cancel]
  have he : screeningScore B b 1 p 0 = 1 := by
    dsimp only [screeningScore]
    dsimp only [y] at hy
    rw [hg, hy]
    norm_num [B, EuclideanSpace.inner_single_left, p, b]
  have hn : p 0 ≠ 0 := by norm_num [p]
  exact ⟨hp, hg, he, hn, fun h => hn (h he.le p hp)⟩

theorem identified_orbit :
    let B := ContinuousLinearMap.id ℝ Plane
    let b : Plane := !₂[2, 1 / 4]
    let w : Plane := !₂[1 / 2, 1 / 4]
    let p : Plane := !₂[1, 0]
    let T := proximalGradientStep (lassoSmooth B b) (lassoPenalty 1) (1 / 2)
    let x := fun k : ℕ => T^[k] w
    screeningScore B b 1 (x 0) 1 < 1 ∧ x 0 1 ≠ 0 ∧
      Tendsto x atTop (𝓝 p) ∧ (∀ᶠ k in atTop, Real.sign (x k 0) = 1 ∧ x k 1 = 0) ∧
      ∃ α > 0, ∃ N ≥ 1, IdentifiedRateFrom (lassoObjective B b 1) x p α (1 / 2) N := by
  intro B b w p T x
  obtain ⟨q, hq, hx, _, h⟩ := proximalGradient B b (x := x) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num [B]) (fun k => Function.iterate_succ_apply' T k w)
  have hp : IsMinOn (lassoObjective B b 1) univ p := equality_not_safe.1
  have hqp : q = p := sub_left_inj.mp ((lasso_dual_optimal_iff B b zero_lt_one hp).mp
    ((lasso_dual_optimal_iff B b zero_lt_one hq).mpr rfl))
  subst q
  have hs (j : Fin 2) : p j = 0 → |B.adjoint (B p - b) j| < 1 := by
    fin_cases j <;> norm_num [p, B, b, ContinuousLinearMap.adjoint_id]
  obtain ⟨hid, hrate⟩ := h hs
  obtain ⟨α, hα, N, hN, _, hr⟩ := hrate ((lasso_active_columns_iff B p).mpr fun _ _ hd => hd)
  obtain ⟨_, _, hsafe, hw, _⟩ := screen_before_optimality
  refine ⟨hsafe, hw, hx, ?_, α, hα, N, hN, hr⟩
  filter_upwards [hid] with k hk
  simpa [p] using And.intro (hk.2 0) (hk.2 1)

end Optimlib.Examples.Lasso

#print axioms Optimlib.Examples.Lasso.screeningScore
#print axioms Optimlib.Examples.Lasso.screening_certificate
#print axioms Optimlib.Examples.Lasso.proximalGradient
#print axioms Optimlib.Examples.Lasso.screen_before_optimality
#print axioms Optimlib.Examples.Lasso.equality_not_safe
#print axioms Optimlib.Examples.Lasso.identified_orbit
