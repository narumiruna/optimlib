/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Metric Set
open scoped Topology

namespace Optimlib.Examples.SemismoothNewton

local notation "I₁" => ContinuousLinearMap.id ℝ ℝ

/-- Opposite directions must have opposite derivatives at a smooth point. -/
theorem not_smooth_of_directions {f : ℝ → ℝ} {a b : ℝ}
    (ha : HasRightDerivative f 0 1 a) (hb : HasRightDerivative f 0 (-1) b) (hne : -a ≠ b) :
    ¬ DifferentiableAt ℝ f 0 := by
  intro hd
  have hp := tendsto_nhds_unique (hasRightDerivative_fderiv hd 1) ha
  have hn := tendsto_nhds_unique (hasRightDerivative_fderiv hd (-1)) hb
  rw [map_neg, hp] at hn
  exact hne hn

/-! ## Absolute value: Bouligand regularity does not imply Clarke regularity. -/

theorem abs_positive {x : ℝ} (hx : 0 < x) : HasFDerivAt abs I₁ x := by
  apply (hasFDerivAt_id x).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hx] with y hy using abs_of_pos hy

theorem abs_negative {x : ℝ} (hx : x < 0) : HasFDerivAt abs (-I₁) x := by
  apply (hasFDerivAt_id x).neg.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds hx] with y hy using abs_of_neg hy

theorem abs_direction (d : ℝ) : HasRightDerivative abs 0 d |d| := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp [smul_eq_mul, abs_mul, abs_of_pos ht', inv_mul_cancel_left₀ ht'.ne']

theorem abs_not_smooth : ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 :=
  not_smooth_of_directions (abs_direction 1) (abs_direction (-1)) (by norm_num)

/-- Both slopes occur as limits, and no third slope can occur. -/
theorem abs_bJacobian : bJacobian abs 0 = {I₁, -I₁} := by
  apply Subset.antisymm
  · apply bJacobian_subset_of_eventually ((finite_singleton _).insert _).isClosed
    refine Eventually.of_forall fun y hy => ?_
    rcases lt_trichotomy y 0 with h | rfl | h
    · simp [(abs_negative h).fderiv]
    · exact (abs_not_smooth hy).elim
    · simp [(abs_positive h).fderiv]
  · let u := fun n : ℕ => 1 / ((n : ℝ) + 1)
    have hpos (n : ℕ) : 0 < u n := by unfold u; positivity
    have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hn : Tendsto (fun n => -u n) atTop (𝓝 0) := by simpa using hu.neg
    rw [insert_subset_iff, singleton_subset_iff]
    exact ⟨mem_bJacobian_of_tendsto hu tendsto_const_nhds (.of_forall fun n =>
      mem_bJacobian_of_hasFDerivAt (abs_positive (hpos n))),
      mem_bJacobian_of_tendsto hn tendsto_const_nhds (.of_forall fun n =>
        mem_bJacobian_of_hasFDerivAt (abs_negative (neg_neg_of_pos (hpos n))))⟩

theorem abs_b_regular : ∀ V ∈ bJacobian (abs : ℝ → ℝ) 0, V.IsInvertible := by
  rw [abs_bJacobian]
  simp only [mem_insert_iff, mem_singleton_iff]
  rintro _ (rfl | rfl)
  · exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  · exact ⟨ContinuousLinearEquiv.neg ℝ, rfl⟩

theorem abs_clarke_zero : (0 : ℝ →L[ℝ] ℝ) ∈ clarkeJacobian abs 0 := by
  have hs := bJacobian_subset_clarkeJacobian (abs : ℝ → ℝ) 0
  rw [abs_bJacobian, insert_subset_iff, singleton_subset_iff] at hs
  simpa only [midpoint_self_neg] using (convex_clarkeJacobian abs 0).midpoint_mem hs.1 hs.2

/-- The singular Clarke matrix at the root admits every next point. -/
theorem abs_clarke_failure :
    (¬ ∀ V ∈ clarkeJacobian (abs : ℝ → ℝ) 0, V.IsInvertible) ∧
    ∃ V ∈ clarkeJacobian (abs : ℝ → ℝ) 0, ¬ ∃! y, V (y - 0) = -|0| := by
  refine ⟨fun h => ?_, 0, abs_clarke_zero, fun hu => ?_⟩
  · exact one_ne_zero ((h 0 abs_clarke_zero).injective (a₁ := 1) (a₂ := 0) (by simp))
  · exact one_ne_zero (hu.unique (y₁ := 1) (y₂ := 0) (by simp) (by simp))

theorem abs_strong : StronglySemismoothAt (abs : ℝ → ℝ) 0 := by
  have hL : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
  refine StronglySemismoothAt.of_fderiv (locallyLipschitzAt_of_lipschitzWith hL 0)
    (fun d => ⟨_, abs_direction d⟩) ⟨1, zero_lt_one, .of_forall fun y hy => ?_⟩
  rcases lt_trichotomy y 0 with h | rfl | h
  · simp [(abs_negative h).fderiv, abs_of_neg h, sq_nonneg]
  · exact (abs_not_smooth hy).elim
  · simp [(abs_positive h).fderiv, abs_of_pos h, sq_nonneg]

/-- All Bouligand selections have the local quadratic guarantee. -/
theorem abs_b_quadratic :
    ∃ r C, SemismoothNewtonQuadraticBall (abs : ℝ → ℝ) (bJacobian abs) 0 r C :=
  abs_strong.semismoothNewton_local_bJacobian abs_zero abs_b_regular

/-- A singular selection can send the root to `1` on every other step. -/
theorem abs_clarke_oscillation :
    ∃ (u : ℕ → ℝ) (V : ℕ → ℝ →L[ℝ] ℝ), u 0 = 0 ∧
      IsSemismoothNewtonOrbit abs (clarkeJacobian abs) u V ∧ ¬ Tendsto u atTop (𝓝 0) := by
  let u := fun k : ℕ => if Even k then (0 : ℝ) else 1
  let V := fun k : ℕ => if Even k then (0 : ℝ →L[ℝ] ℝ) else I₁
  refine ⟨u, V, by simp [u], ⟨fun k => ?_, fun k => ?_⟩, fun ht => ?_⟩
  · by_cases hk : Even k
    · simpa [u, V, hk] using abs_clarke_zero
    · simpa [u, V, hk] using bJacobian_subset_clarkeJacobian abs 1
        (mem_bJacobian_of_hasFDerivAt (abs_positive zero_lt_one))
  · by_cases hk : Even k <;> simp [u, V, Nat.even_add_one, hk]
  · have h : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (0 + 0)) := by
      refine (ht.add (ht.comp (tendsto_add_atTop_nat 1))).congr fun k => ?_
      by_cases hk : Even k <;> simp [u, Nat.even_add_one, hk]
    simpa using tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h

/-! ## The square: a strongly semismooth equation with a singular root. -/

local notation "square" => (fun x : ℝ => x ^ 2)

theorem square_derivative (x : ℝ) : HasDerivAt square (2 * x) x := by
  simpa using hasDerivAt_pow 2 x

theorem square_clarke (x : ℝ) : clarkeJacobian square x = {fderiv ℝ square x} := by
  have hC : ContDiff ℝ 1 square := by fun_prop
  have hb : bJacobian square x = {fderiv ℝ square x} := by
    refine eq_singleton_iff_unique_mem.mpr ⟨fderiv_mem_bJacobian
      (square_derivative x).differentiableAt, fun V hV => ?_⟩
    obtain ⟨y, -, hy, hlim⟩ := mem_bJacobian_iff.mp hV
    exact tendsto_nhds_unique hlim ((hC.continuous_fderiv one_ne_zero).tendsto x |>.comp hy)
  rw [clarkeJacobian, hb, convexHull_singleton]

theorem square_strong_singular : StronglySemismoothAt square 0 ∧
    (0 : ℝ →L[ℝ] ℝ) ∈ bJacobian square 0 ∧ ¬ (fderiv ℝ square 0).IsInvertible := by
  have hz : fderiv ℝ square 0 = 0 := by
    rw [(square_derivative 0).hasFDerivAt.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    simp
  refine ⟨?_, hz ▸ fderiv_mem_bJacobian (square_derivative 0).differentiableAt, fun hi => ?_⟩
  · have hC : ContDiffAt ℝ 1 square 0 := by fun_prop
    refine StronglySemismoothAt.of_fderiv hC.exists_lipschitzOnWith
      (fun d => ⟨_, hasRightDerivative_fderiv (square_derivative 0).differentiableAt d⟩)
      ⟨1, zero_lt_one, .of_forall fun y _ => ?_⟩
    rw [(square_derivative y).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
      smul_eq_mul, show y ^ 2 - 0 ^ 2 - (y - 0) * (2 * y) = -(y ^ 2) by ring]
    simp [norm_pow]
  · exact one_ne_zero (hi.injective (a₁ := 1) (a₂ := 0) (by rw [hz]; simp))

/-- No alternate selection can improve the factor of one half at a positive iterate. -/
theorem square_half_step {x : ℝ} (hx : 0 < x) {V : ℝ →L[ℝ] ℝ} (hV : V ∈ clarkeJacobian square x)
    (y : ℝ) : V (y - x) = -(x ^ 2) ↔ y = x / 2 := by
  rw [square_clarke, mem_singleton_iff] at hV
  rw [hV, (square_derivative x).hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  constructor
  · intro h
    apply mul_left_cancel₀ hx.ne'
    linarith only [h]
  · rintro rfl
    ring

/-- From every positive start, convergence occurs but the superlinear conclusion fails. -/
theorem square_not_superlinear (a : ℝ) (ha : 0 < a) :
    ∃ (u : ℕ → ℝ) (V : ℕ → ℝ →L[ℝ] ℝ), u 0 = a ∧
      IsSemismoothNewtonOrbit square (bJacobian square) u V ∧
      (∀ k, 0 < u k ∧ u (k + 1) = u k / 2) ∧ Tendsto u atTop (𝓝 0) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, dist (u (k + 1)) 0 ≤ ε * dist (u k) 0) := by
  let u := fun k : ℕ => (1 / 2 : ℝ) ^ k * a
  let V := fun k => fderiv ℝ square (u k)
  have hV (k : ℕ) : V k ∈ bJacobian square (u k) :=
    fderiv_mem_bJacobian (square_derivative _).differentiableAt
  have hpos (k) : 0 < u k := by unfold u; positivity
  have hstep (k) : u (k + 1) = u k / 2 := by unfold u; rw [pow_succ]; ring
  refine ⟨u, V, by simp [u], ⟨hV, fun k =>
    (square_half_step (hpos k) (bJacobian_subset_clarkeJacobian square _ (hV k)) _).mpr
      (hstep k)⟩, fun k => ⟨hpos k, hstep k⟩, ?_, fun he => ?_⟩
  · simpa [u] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const a
  · obtain ⟨k, hk⟩ := (he (1 / 4) (by norm_num)).exists
    rw [Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos (hpos _),
      abs_of_pos (hpos _), hstep] at hk
    linarith only [hk, hpos k]

/-! ## A nonsmooth, Clarke-regular root with a nonzero quadratic remainder. -/

noncomputable def kink (x : ℝ) : ℝ := x + |x| / 2 + x ^ 2

theorem kink_direction (d : ℝ) : HasRightDerivative kink 0 d (d + |d| / 2) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h : Tendsto (fun t : ℝ => (d + |d| / 2) + t * d ^ 2) (𝓝[>] 0) (𝓝 (d + |d| / 2)) := by
    simpa using (ht.mul_const (d ^ 2)).const_add (d + |d| / 2)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [kink, smul_eq_mul, zero_add, abs_mul, abs_of_pos ht', abs_zero]
  field_simp
  ring

theorem kink_not_smooth : ¬ DifferentiableAt ℝ kink 0 :=
  not_smooth_of_directions (kink_direction 1) (kink_direction (-1)) (by norm_num)

/-- The two smooth pieces have linear coefficients `1/2` and `3/2`. -/
theorem kink_model {x : ℝ} (hx : x ≠ 0) :
    ∃ a : ℝ, 1 / 2 ≤ a ∧ kink x = a * x + x ^ 2 ∧ HasDerivAt kink (a + 2 * x) x := by
  have hpiece : ∃ a : ℝ, 1 / 2 ≤ a ∧ kink =ᶠ[𝓝 x] fun y => a * y + y ^ 2 := by
    rcases hx.lt_or_gt with h | h
    · refine ⟨1 / 2, le_rfl, ?_⟩
      filter_upwards [Iio_mem_nhds h] with y hy
      rw [kink, abs_of_neg hy]
      ring
    · refine ⟨3 / 2, by norm_num, ?_⟩
      filter_upwards [Ioi_mem_nhds h] with y hy
      rw [kink, abs_of_pos hy]
      ring
  obtain ⟨a, ha, he⟩ := hpiece
  refine ⟨a, ha, he.eq_of_nhds, ?_⟩
  simpa using (((hasDerivAt_id' x).const_mul a).fun_add
    (square_derivative x)).congr_of_eventuallyEq he

theorem kink_strong : StronglySemismoothAt kink 0 := by
  have hL : LipschitzWith 1 (fun x : ℝ => |x| / 2) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_abs_sub_abs_le_abs_sub x y, abs_nonneg (x - y)]
  have hC : ContDiffAt ℝ 1 square 0 := by fun_prop
  obtain ⟨K, s, hs, hK⟩ := hC.exists_lipschitzOnWith
  refine StronglySemismoothAt.of_fderiv
    ⟨_, s, hs, (LipschitzWith.id.add hL).lipschitzOnWith.add hK⟩
    (fun d => ⟨_, kink_direction d⟩) ⟨1, zero_lt_one, .of_forall fun x hd => ?_⟩
  obtain ⟨a, -, hx, ha⟩ := kink_model (show x ≠ 0 from fun e => kink_not_smooth (e ▸ hd))
  rw [ha.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, hx,
    show kink 0 = 0 by norm_num [kink],
    show a * x + x ^ 2 - 0 - (x - 0) * (a + 2 * x) = -(x ^ 2) by ring]
  simp [norm_pow]

/-- The limiting lower slope bound survives convexification. -/
theorem kink_slope {V : ℝ →L[ℝ] ℝ} (hV : V ∈ clarkeJacobian kink 0) : 1 / 2 ≤ V 1 := by
  let ev := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hb : bJacobian kink 0 ⊆ {W | 1 / 2 ≤ ev W} := by
    intro W hW
    obtain ⟨u, hd, hu, hlim⟩ := mem_bJacobian_iff.mp hW
    have hl : Tendsto (fun k => 1 / 2 + 2 * u k) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [mul_zero, add_zero] using (hu.const_mul 2).const_add (1 / 2)
    refine le_of_tendsto_of_tendsto' hl ((ev.continuous.tendsto W).comp hlim) fun k => ?_
    obtain ⟨a, ha, -, he⟩ := kink_model (show u k ≠ 0 from fun e => kink_not_smooth (e ▸ hd k))
    change 1 / 2 + 2 * u k ≤ fderiv ℝ kink (u k) 1
    rw [he.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    exact add_le_add_left ha _
  exact convexHull_min hb (convex_halfSpace_ge ev.toLinearMap.isLinear _) hV

theorem kink_clarke_regular : ∀ V ∈ clarkeJacobian kink 0, V.IsInvertible := by
  intro V hV
  apply isInvertible_of_inner_pos
  intro u hu
  have he : V u = u * V 1 := by simpa [smul_eq_mul] using V.map_smul u 1
  have hp : 0 < V 1 := lt_of_lt_of_le (by norm_num) (kink_slope hV)
  rw [Real.inner_apply, he, mul_right_comm, ← sq]
  exact mul_pos (sq_pos_of_ne_zero hu) hp

/-- Every start in a common closed ball admits an orbit. All orbits there have
one quadratic bound, the superlinear estimate and the root as limit. -/
theorem kink_all_orbits :
    ∃ r > 0, ∃ C > 0,
      (∀ z ∈ closedBall (0 : ℝ) r, ∃ u V, u 0 = z ∧
        IsSemismoothNewtonOrbit kink (clarkeJacobian kink) u V) ∧
      ∀ u V, IsSemismoothNewtonOrbit kink (clarkeJacobian kink) u V →
        u 0 ∈ closedBall (0 : ℝ) r →
        (∀ k, u k ∈ closedBall (0 : ℝ) r ∧ dist (u (k + 1)) 0 ≤ C * dist (u k) 0 ^ 2) ∧
        Tendsto u atTop (𝓝 0) ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, dist (u (k + 1)) 0 ≤ ε * dist (u k) 0) ∧
        (∀ n, u n = 0 → ∀ k ≥ n, u k = 0) := by
  obtain ⟨r, C, h⟩ := kink_strong.semismoothNewton_local_clarkeJacobian
    (by norm_num [kink]) kink_clarke_regular
  exact ⟨r, h.radius_pos, C, h.C_pos, fun _ hz => h.exists_orbit hz, fun _ _ hu h₀ =>
    ⟨fun k => ⟨h.mem hu h₀ k, h.dist_succ_le_sq hu h₀ k⟩, h.tendsto hu h₀,
      h.superlinear hu h₀, fun _ hn => h.stays_at_root hu h₀ hn⟩⟩

/-! ## A family not equal to the generalized Jacobian of its equation. -/

/-- Perturb the identity by the current point times any Clarke slope of absolute value. -/
noncomputable def tilted (x : ℝ) : Set (ℝ →L[ℝ] ℝ) :=
  (fun V => I₁ + x • V) '' clarkeJacobian abs 0

theorem tilted_family : IsNewtonFamilyAt tilted 0 := by
  apply IsNewtonFamilyAt.image (g := fun _ : ℝ => (0 : ℝ)) (A := fun x V => I₁ + x • V)
    abs_strong.lipschitz.clarkeJacobian_family continuousAt_const
  intro V _
  unfold Function.uncurry
  fun_prop

/-- Away from the root at least one model is not a Clarke matrix for the identity. -/
theorem tilted_not_jacobian {x : ℝ} (hx : x ≠ 0) :
    ¬ tilted x ⊆ clarkeJacobian id x := by
  have hc : clarkeJacobian id x ⊆ {I₁} := by
    apply clarkeJacobian_subset_of_eventually isClosed_singleton (convex_singleton _)
    exact .of_forall fun y _ => (hasFDerivAt_id y).fderiv
  have hI : I₁ ∈ clarkeJacobian abs 0 :=
    bJacobian_subset_clarkeJacobian abs 0 (by simp [abs_bJacobian])
  intro h
  have he : I₁ + x • I₁ = I₁ := hc (h ⟨I₁, hI, rfl⟩)
  have := DFunLike.congr_fun he 1
  exact hx (by simpa using this)

/-- A root test and a uniform quadratic remainder suffice for all index-dependent
choices from a continuum of models, even though some are not derivatives. -/
theorem tilted_selections :
    ∃ r > 0, ∃ C > 0, ∀ a ∈ closedBall (0 : ℝ) r,
      ∀ V : ℕ → ℝ →L[ℝ] ℝ, (∀ k, V k ∈ clarkeJacobian abs 0) →
      ∃ u : ℕ → ℝ, u 0 = a ∧
        IsSemismoothNewtonOrbit id tilted u (fun k => I₁ + u k • V k) ∧
        (∀ k, dist (u (k + 1)) 0 ≤ C * dist (u k) 0 ^ 2) ∧ Tendsto u atTop (𝓝 0) := by
  have hi : ∀ W ∈ tilted 0, W.IsInvertible := by
    rintro _ ⟨V, -, rfl⟩
    change (I₁ + (0 : ℝ) • V).IsInvertible
    rw [zero_smul, add_zero]
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, rfl⟩
  have hrem (x : ℝ) (W : ℝ →L[ℝ] ℝ) (hW : W ∈ tilted x) :
      ‖id x - id 0 - W (x - 0)‖ ≤ 1 * ‖x - 0‖ ^ 2 := by
    obtain ⟨V, hV, rfl⟩ := hW
    have hL : LipschitzWith 1 (abs : ℝ → ℝ) := lipschitzWith_one_norm
    have hb : ‖V‖ ≤ (1 : ℝ) := clarkeJacobian_norm_le hL.lipschitzOnWith univ_mem hV
    simp only [id_eq, sub_zero, one_mul]
    change ‖x - (x + x • V x)‖ ≤ _
    rw [sub_add_cancel_left, norm_neg, norm_smul, sq]
    exact mul_le_mul_of_nonneg_left ((V.le_of_opNorm_le hb x).trans (one_mul _).le) (norm_nonneg _)
  obtain ⟨r, C, h⟩ := semismoothNewton_local_quadratic (f := id) rfl tilted_family hi
    ⟨1, zero_lt_one, .of_forall hrem⟩
  refine ⟨r, h.radius_pos, C, h.C_pos, fun a ha V hV => ?_⟩
  obtain ⟨u, hu, horb⟩ := h.exists_orbit_of_selection ha (fun k x => I₁ + x • V k)
    (fun k _ _ => ⟨V k, hV k, rfl⟩)
  have h₀ : u 0 ∈ closedBall (0 : ℝ) r := hu.symm ▸ ha
  exact ⟨u, hu, horb, h.dist_succ_le_sq horb h₀, h.tendsto horb h₀⟩

end Optimlib.Examples.SemismoothNewton

#print axioms Optimlib.IsNewtonFamilyAt
#print axioms Optimlib.IsNewtonFamilyAt.exists_subseq
#print axioms Optimlib.IsNewtonFamilyAt.image
#print axioms Optimlib.newtonFamily_regular_near
#print axioms Optimlib.semismoothNewton_step_bound
#print axioms Optimlib.IsSemismoothNewtonOrbit
#print axioms Optimlib.SemismoothNewtonBall
#print axioms Optimlib.SemismoothNewtonQuadraticBall
#print axioms Optimlib.semismoothNewton_local
#print axioms Optimlib.semismoothNewton_local_quadratic
#print axioms Optimlib.SemismoothNewtonBall.existsUnique_step
#print axioms Optimlib.SemismoothNewtonBall.step_mem
#print axioms Optimlib.SemismoothNewtonBall.exists_orbit_of_selection
#print axioms Optimlib.SemismoothNewtonBall.exists_orbit
#print axioms Optimlib.SemismoothNewtonBall.mem
#print axioms Optimlib.SemismoothNewtonBall.tendsto
#print axioms Optimlib.SemismoothNewtonBall.superlinear
#print axioms Optimlib.SemismoothNewtonBall.stays_at_root
#print axioms Optimlib.SemismoothNewtonQuadraticBall.dist_succ_le_sq
#print axioms Optimlib.IsSemismoothNewtonOrbit.clarkeJacobian
#print axioms Optimlib.LocallyLipschitzAt.bJacobian_family
#print axioms Optimlib.LocallyLipschitzAt.clarkeJacobian_family
#print axioms Optimlib.LocallyLipschitzAt.bJacobian_regular_near
#print axioms Optimlib.LocallyLipschitzAt.clarkeJacobian_regular_near
#print axioms Optimlib.SemismoothAt.semismoothNewton_local_bJacobian
#print axioms Optimlib.SemismoothAt.semismoothNewton_local_clarkeJacobian
#print axioms Optimlib.StronglySemismoothAt.semismoothNewton_local_bJacobian
#print axioms Optimlib.StronglySemismoothAt.semismoothNewton_local_clarkeJacobian
#print axioms Optimlib.Examples.SemismoothNewton.not_smooth_of_directions
#print axioms Optimlib.Examples.SemismoothNewton.abs_positive
#print axioms Optimlib.Examples.SemismoothNewton.abs_negative
#print axioms Optimlib.Examples.SemismoothNewton.abs_direction
#print axioms Optimlib.Examples.SemismoothNewton.abs_not_smooth
#print axioms Optimlib.Examples.SemismoothNewton.abs_bJacobian
#print axioms Optimlib.Examples.SemismoothNewton.abs_b_regular
#print axioms Optimlib.Examples.SemismoothNewton.abs_clarke_zero
#print axioms Optimlib.Examples.SemismoothNewton.abs_clarke_failure
#print axioms Optimlib.Examples.SemismoothNewton.abs_strong
#print axioms Optimlib.Examples.SemismoothNewton.abs_b_quadratic
#print axioms Optimlib.Examples.SemismoothNewton.abs_clarke_oscillation
#print axioms Optimlib.Examples.SemismoothNewton.square_derivative
#print axioms Optimlib.Examples.SemismoothNewton.square_clarke
#print axioms Optimlib.Examples.SemismoothNewton.square_strong_singular
#print axioms Optimlib.Examples.SemismoothNewton.square_half_step
#print axioms Optimlib.Examples.SemismoothNewton.square_not_superlinear
#print axioms Optimlib.Examples.SemismoothNewton.kink
#print axioms Optimlib.Examples.SemismoothNewton.kink_direction
#print axioms Optimlib.Examples.SemismoothNewton.kink_not_smooth
#print axioms Optimlib.Examples.SemismoothNewton.kink_model
#print axioms Optimlib.Examples.SemismoothNewton.kink_strong
#print axioms Optimlib.Examples.SemismoothNewton.kink_slope
#print axioms Optimlib.Examples.SemismoothNewton.kink_clarke_regular
#print axioms Optimlib.Examples.SemismoothNewton.kink_all_orbits
#print axioms Optimlib.Examples.SemismoothNewton.tilted
#print axioms Optimlib.Examples.SemismoothNewton.tilted_family
#print axioms Optimlib.Examples.SemismoothNewton.tilted_not_jacobian
#print axioms Optimlib.Examples.SemismoothNewton.tilted_selections
