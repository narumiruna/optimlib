import Optimlib

set_option autoImplicit false

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Optimlib.Examples.Lasso

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup K]
  [InnerProductSpace ℝ K] [FiniteDimensional ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r t : ℝ}

noncomputable def screeningScore (r : ℝ) (w : EuclideanSpace ℝ ι) (j : ι) : ℝ :=
  lassoScreeningScore B b r w j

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
    dsimp only [screeningScore, lassoScreeningScore, lassoScaledGap]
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
    dsimp only [screeningScore, lassoScreeningScore, lassoScaledGap]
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

private abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def duplicateDesign : Space →L[ℝ] ℝ := innerSL ℝ !₂[1, 1, 1 / 2]

private theorem design_apply (w : Space) :
    duplicateDesign w = w 0 + w 1 + w 2 / 2 := by
  norm_num [duplicateDesign, PiLp.inner_apply, Fin.sum_univ_succ, Real.inner_apply]
  ring

private theorem design_column (j : Fin 3) :
    duplicateDesign (EuclideanSpace.single j 1) = if j = 2 then 1 / 2 else 1 := by
  fin_cases j <;> norm_num [design_apply, EuclideanSpace.single, PiLp.single_apply]

private theorem design_adjoint (y : ℝ) (j : Fin 3) :
    duplicateDesign.adjoint y j = (if j = 2 then 1 / 2 else 1) * y := by
  simpa only [design_column, Real.inner_apply, EuclideanSpace.inner_single_left, map_one,
    one_mul] using duplicateDesign.adjoint_inner_right (EuclideanSpace.single j 1) y

private theorem design_norm : ‖duplicateDesign‖ = 3 / 2 := by
  rw [duplicateDesign, innerSL_apply_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  norm_num [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, Real.norm_eq_abs]

private theorem design_linfty (y : ℝ) :
    VectorNorm.linfty (Fin 3) (duplicateDesign.adjoint y) = |y| := by
  change ‖(duplicateDesign.adjoint y).ofLp‖ = |y|
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr ?_) ?_
  · intro j
    rw [Real.norm_eq_abs, design_adjoint, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by split <;> norm_num)
  · simpa [Real.norm_eq_abs, design_adjoint] using
      norm_le_pi_norm (duplicateDesign.adjoint y).ofLp 0

private theorem segment_min {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsMinOn (lassoObjective duplicateDesign 2 1) univ !₂[s, 1 - s, 0] := by
  rw [lasso_minimizer_iff _ _ zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one]
  intro j
  fin_cases j <;> norm_num [design_adjoint, design_apply, abs_of_nonneg hs.1,
    abs_of_nonneg (sub_nonneg.mpr hs.2)]

theorem duplicate_minimizers :
    minimizers (lassoObjective duplicateDesign 2 1) univ =
      (fun s : ℝ => !₂[s, 1 - s, 0]) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨_, hp⟩
    have hu := segment_min (left_mem_Icc.mpr zero_le_one)
    have h := (lasso_dual_optimal_iff _ _ zero_lt_one hu).mp
      ((lasso_dual_optimal_iff _ _ zero_lt_one hp).mpr rfl)
    have he : duplicateDesign p - 2 = -1 := by
      rw [h]
      norm_num [design_apply]
    rw [lasso_minimizer_iff _ _ zero_lt_one, mem_convexSubdiff_lassoPenalty_iff zero_lt_one,
      he] at hp
    have h₀ := (hp 0).2
    have h₁ := (hp 1).2
    have h₂ := (hp 2).2
    norm_num [design_adjoint] at h₀ h₁ h₂
    have hz : p 2 = 0 := by linarith only [h₂, le_abs_self (p 2), neg_le_abs (p 2)]
    rw [design_apply, hz] at he
    refine ⟨p 0, ⟨?_, ?_⟩, ?_⟩
    · linarith only [h₀, abs_nonneg (p 0)]
    · linarith only [he, h₁, abs_nonneg (p 1)]
    · ext j
      fin_cases j <;> norm_num [hz]
      linarith only [he]
  · rintro ⟨s, hs, rfl⟩
    exact ⟨mem_univ _, segment_min hs⟩

noncomputable def duplicateOrbit (k : ℕ) : Space :=
  (proximalGradientStep (lassoSmooth duplicateDesign 2) (lassoPenalty 1) (1 / 4))^[k] 0

theorem duplicate_saturated (w : Space) : lassoScreened duplicateDesign 2 1 w ⊆ {2} := by
  intro j hj
  by_contra h
  have hu := segment_min (left_mem_Icc.mpr zero_le_one)
  have hs := le_lassoScreeningScore duplicateDesign 2 zero_lt_one w hu j
  change lassoScreeningScore duplicateDesign 2 1 w j < 1 at hj
  have he := hs.trans_lt hj
  change j ≠ 2 at h
  rw [design_column, ite_eq_right h] at he
  norm_num [design_apply, Real.inner_apply] at he

theorem duplicate_first_step :
    let Δ := lassoScaledGap duplicateDesign 2 1
    let score := lassoScreeningScore duplicateDesign 2 1
    let screened := lassoScreened duplicateDesign 2 1
    duplicateOrbit 0 = 0 ∧ duplicateOrbit 1 = !₂[1 / 4, 1 / 4, 0] ∧
      Δ (duplicateOrbit 0) = 1 / 2 ∧ Δ (duplicateOrbit 1) = 1 / 8 ∧
      score (duplicateOrbit 0) 2 = 1 ∧ score (duplicateOrbit 1) 2 = 3 / 4 ∧
      screened (duplicateOrbit 0) = ∅ ∧ screened (duplicateOrbit 1) = {2} := by
  intro Δ score screened
  let w : Space := !₂[1 / 4, 1 / 4, 0]
  have h₁ : duplicateOrbit 1 = w := by
    ext j
    rw [duplicateOrbit, Function.iterate_one,
      proximalGradientStep_lasso _ _ zero_lt_one (by norm_num)]
    fin_cases j <;> norm_num [design_adjoint, softThreshold, w]
  have hy₀ : lassoScaledResidual duplicateDesign 2 1 0 = -1 := by
    norm_num [lassoScaledResidual, design_linfty, max_def]
  have hy₁ : lassoScaledResidual duplicateDesign 2 1 w = -1 := by
    norm_num [lassoScaledResidual, design_linfty, design_apply, w, max_def]
  have hg₀ : Δ 0 = 1 / 2 := by
    norm_num [Δ, lassoScaledGap, hy₀, lassoGap, lassoObjective, Real.norm_eq_abs, Real.inner_apply]
  have hg₁ : Δ w = 1 / 8 := by
    have hw : VectorNorm.l1 (Fin 3) w = 1 / 2 := by
      change (∑ j, |w j|) = 1 / 2
      norm_num [w, Fin.sum_univ_succ]
    dsimp only [Δ]
    rw [lassoScaledGap, hy₁, lassoGap, lassoObjective, hw]
    norm_num [w, design_apply, Real.norm_eq_abs, Real.inner_apply]
  dsimp only [Δ] at hg₀ hg₁
  have hs₀ : score 0 2 = 1 := by
    dsimp only [score, lassoScreeningScore]
    rw [hg₀, hy₀, design_column]
    norm_num [Real.inner_apply, Real.norm_eq_abs]
  have hs₁ : score w 2 = 3 / 4 := by
    dsimp only [score, lassoScreeningScore]
    have hs : Real.sqrt (2 * (1 / 8)) = 1 / 2 :=
      (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [hg₁, hy₁, hs, design_column]
    norm_num [Real.inner_apply, Real.norm_eq_abs]
  rw [h₁]
  refine ⟨rfl, rfl, hg₀, hg₁, hs₀, hs₁, eq_empty_iff_forall_notMem.mpr ?_, ?_⟩
  · intro j hj
    have hj' : j = 2 := duplicate_saturated _ hj
    subst j
    exact hs₀.ge.not_gt hj
  · exact Set.Subset.antisymm (duplicate_saturated w) (singleton_subset_iff.mpr
      (show score w 2 < 1 by rw [hs₁]; norm_num))

theorem duplicate_optimum {p : Space}
    (hp : IsMinOn (lassoObjective duplicateDesign 2 1) univ p) :
    duplicateDesign p = 1 ∧ lassoObjective duplicateDesign 2 1 p = 3 / 2 := by
  obtain ⟨s, hs, rfl⟩ := duplicate_minimizers.subset ⟨mem_univ p, hp⟩
  have hw : VectorNorm.l1 (Fin 3) !₂[s, 1 - s, 0] = 1 := by
    change (∑ j : Fin 3, |(!₂[s, 1 - s, 0] : Space) j|) = 1
    norm_num [Fin.sum_univ_succ, abs_of_nonneg hs.1, abs_of_nonneg (sub_nonneg.mpr hs.2)]
  norm_num [lassoObjective, hw, design_apply, Real.norm_eq_abs]

theorem duplicate_orbit_rate :
    let P := lassoObjective duplicateDesign 2 1
    let screened := lassoScreened duplicateDesign 2 1
    ∃ α > 0, let q := 1 - min 1 (α * (1 / 4) / 2) / 2
      q ∈ Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ, P (duplicateOrbit k) - 3 / 2 ≤ q ^ k * (1 / 2) ∧
        Metric.infDist (duplicateOrbit k) (minimizers P univ) ≤
          Real.sqrt (1 / α) * Real.sqrt q ^ k ∧
        lassoScaledGap duplicateDesign 2 1 (duplicateOrbit k) ≤ 49 / 2 * Real.sqrt q ^ k ∧
        (7 * (q ^ (1 / 4 : ℝ)) ^ k < 1 / 2 → screened (duplicateOrbit k) = {2})) ∧
      ∀ᶠ k in atTop, screened (duplicateOrbit k) = {2} := by
  intro P screened
  let T := proximalGradientStep (lassoSmooth duplicateDesign 2) (lassoPenalty 1) (1 / 4)
  obtain ⟨p, hp, α, hα, hq, hrate⟩ := lasso_proximalGradient_rate duplicateDesign 2
    (x := duplicateOrbit) zero_lt_one (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num [design_norm]) (fun k => Function.iterate_succ_apply' T k 0)
  let q := 1 - min 1 (α * (1 / 4) / 2) / 2
  obtain ⟨hpred, hopt⟩ := duplicate_optimum hp
  have he₀ : lassoObjective duplicateDesign 2 1 (duplicateOrbit 0) -
      lassoObjective duplicateDesign 2 1 p = 1 / 2 := by
    rw [hopt]
    norm_num [duplicateOrbit, lassoObjective, Real.norm_eq_abs]
  have hD : lassoGapRateConstant duplicateDesign 2 1 (1 / 2) = 49 / 2 := by
    norm_num [lassoGapRateConstant, design_norm, Real.norm_eq_abs]
  have hroot : Real.sqrt (2 * (49 / 2)) = 7 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  simp only [he₀, show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hrate
  have hscreen (k : ℕ) (hm : 7 * (q ^ (1 / 4 : ℝ)) ^ k < 1 / 2) :
      screened (duplicateOrbit k) = {2} := by
    refine Set.Subset.antisymm (duplicate_saturated _) (singleton_subset_iff.mpr ?_)
    apply mem_lassoScreened_of_geometric duplicateDesign 2 zero_lt_one hp hq (by norm_num)
      (hrate k).1 2
    rw [design_column, hpred, hD, hroot]
    norm_num [Real.inner_apply, Real.norm_eq_abs] at hm ⊢
    exact hm
  refine ⟨α, hα, hq, fun k => ?_, ?_⟩
  · have hg := lassoScaledGap_le_geometric duplicateDesign 2 zero_lt_one hp hq (by norm_num)
      (hrate k).1
    rw [hD] at hg
    refine ⟨?_, (hrate k).2, hg, hscreen k⟩
    rw [← hopt]
    exact (hrate k).1
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (Real.rpow_nonneg hq.1.le (1 / 4 : ℝ))
      (Real.rpow_lt_one hq.1.le hq.2 (by norm_num))
    have ht' := ht.const_mul 7
    rw [mul_zero] at ht'
    exact (ht'.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono hscreen

end Optimlib.Examples.Lasso

#print axioms Optimlib.Examples.Lasso.screeningScore
#print axioms Optimlib.Examples.Lasso.screening_certificate
#print axioms Optimlib.Examples.Lasso.proximalGradient
#print axioms Optimlib.Examples.Lasso.screen_before_optimality
#print axioms Optimlib.Examples.Lasso.equality_not_safe
#print axioms Optimlib.Examples.Lasso.identified_orbit
#print axioms Optimlib.Examples.Lasso.duplicateDesign
#print axioms Optimlib.Examples.Lasso.duplicate_minimizers
#print axioms Optimlib.Examples.Lasso.duplicateOrbit
#print axioms Optimlib.Examples.Lasso.duplicate_saturated
#print axioms Optimlib.Examples.Lasso.duplicate_first_step
#print axioms Optimlib.Examples.Lasso.duplicate_optimum
#print axioms Optimlib.Examples.Lasso.duplicate_orbit_rate
