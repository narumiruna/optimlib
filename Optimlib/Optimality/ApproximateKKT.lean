module

public import Optimlib.Optimality.MultiplierSet
import Optimlib.Algorithm.ProjectedGradient
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped Topology RealInnerProductSpace

namespace Optimlib.NLP

variable {X ι κ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [Fintype ι] [Fintype κ]
  {f : X → ℝ} {g : ι → X → ℝ} {h : κ → X → ℝ} {x : X}

def AKKT (f : X → ℝ) (g : ι → X → ℝ) (h : κ → X → ℝ) (x : X) : Prop :=
  x ∈ feasibleSet g h ∧ ∃ y : ℕ → X, ∃ p : ℕ → (ι → ℝ) × (κ → ℝ),
    Tendsto y atTop (𝓝 x) ∧ (∀ n i, 0 ≤ (p n).1 i) ∧
    (∀ i, g i x < 0 → ∀ᶠ n in atTop, (p n).1 i = 0) ∧
    Tendsto (fun n => gradient f (y n) + multiplierMap g h (y n) (p n)) atTop (𝓝 0)

theorem KKT.akkt {μ : ι → ℝ} {ν : κ → ℝ} (hk : KKT f g h x μ ν) : AKKT f g h x := by
  refine ⟨hk.feasible, fun _ => x, fun _ => (μ, ν), tendsto_const_nhds,
    fun _ => hk.nonneg, fun i hi => .of_forall fun _ => hk.eq_zero_of_not_active hi.ne, ?_⟩
  simp only [multiplierMap_apply, ← add_assoc, hk.stationarity]
  exact tendsto_const_nhds

private theorem hasDerivAt_posSquare (z : ℝ) :
    HasDerivAt (fun t : ℝ => max t 0 ^ 2) (2 * max z 0) z := by
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [max_eq_right hz.le, mul_zero]
    apply (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hz] with t ht
    simp [max_eq_right (le_of_lt ht)]
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
    refine (show Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 0) by
      simpa using ht.max (tendsto_const_nhds (x := (0 : ℝ)))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (hne : t ≠ 0)
    rcases le_total t 0 with ht' | ht'
    · simp [max_eq_right ht']
    · simp [max_eq_left ht', sq, hne]
  · rw [max_eq_left hz.le]
    have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hz] with t ht
    simp [max_eq_left (le_of_lt ht)]

private noncomputable def violation (g : ι → X → ℝ) (h : κ → X → ℝ) (y : X) : ℝ :=
  ∑ i, max (g i y) 0 ^ 2 + ∑ j, h j y ^ 2

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem violation_nonneg (g : ι → X → ℝ) (h : κ → X → ℝ) (y : X) : 0 ≤ violation g h y :=
  add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] in
private theorem violation_eq_zero : violation g h x = 0 ↔ x ∈ feasibleSet g h := by
  unfold violation
  rw [add_eq_zero_iff_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _), Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [feasibleSet]

private theorem violation_derivative (hg : ∀ i, DifferentiableAt ℝ (g i) x)
    (hh : ∀ j, DifferentiableAt ℝ (h j) x) :
    HasGradientAt (violation g h) (multiplierMap g h x
      (fun i => 2 * max (g i x) 0, fun j => 2 * h j x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt, multiplierMap_apply]
  simp only [map_add, map_sum, map_smul, toDual_gradient]
  refine (HasFDerivAt.fun_sum fun i _ =>
    (hasDerivAt_posSquare (g i x)).comp_hasFDerivAt x (hg i).hasFDerivAt).fun_add
      (HasFDerivAt.fun_sum fun j _ => ?_)
  have hd : HasDerivAt (fun t : ℝ => t ^ 2) (2 * h j x) (h j x) := by
    simpa using hasDerivAt_pow 2 (h j x)
  exact hd.comp_hasFDerivAt x (hh j).hasFDerivAt

private theorem penalty_stationary (hf : DifferentiableAt ℝ f x)
    (hg : ∀ i, DifferentiableAt ℝ (g i) x) (hh : ∀ j, DifferentiableAt ℝ (h j) x)
    {z : X} {c : ℝ} (hc : 0 < c)
    (hm : IsLocalMin (fun y => c * (f y + halfSquaredDist z y) + violation g h y) x) :
    gradient f x + multiplierMap g h x
      (c⁻¹ • (fun i => 2 * max (g i x) 0, fun j => 2 * h j x)) = z - x := by
  have hd : HasGradientAt (fun y => c * (f y + halfSquaredDist z y) + violation g h y)
      (c • (gradient f x + (x - z)) + multiplierMap g h x
        (fun i => 2 * max (g i x) 0, fun j => 2 * h j x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_add]
    exact ((hf.hasGradientAt.hasFDerivAt.fun_add
      (hasGradientAt_halfSquaredDist z x).hasFDerivAt).const_mul c).fun_add
        (violation_derivative hg hh).hasFDerivAt
  have he := (InnerProductSpace.toDual ℝ X).injective
    ((hm.hasFDerivAt_eq_zero hd.hasFDerivAt).trans (map_zero _).symm)
  have hs := congrArg (fun u => c⁻¹ • u) he
  rw [smul_add, inv_smul_smul₀ hc.ne', smul_zero] at hs
  rw [map_smul, ← sub_eq_zero, sub_eq_add_neg, neg_sub, add_right_comm]
  exact hs

theorem akkt_of_localMin (hx : x ∈ feasibleSet g h) (hm : IsLocalMinOn f (feasibleSet g h) x)
    (hf : ContDiffAt ℝ 1 f x) (hg : ∀ i, ContDiffAt ℝ 1 (g i) x)
    (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) : AKKT f g h x := by
  have hnear : ∀ᶠ y in 𝓝 x, (y ∈ feasibleSet g h → f x ≤ f y) ∧
      DifferentiableAt ℝ f y ∧ (∀ i, DifferentiableAt ℝ (g i) y) ∧
      ∀ j, DifferentiableAt ℝ (h j) y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hm, hf.eventually (by simp),
      eventually_all.mpr fun i => (hg i).eventually (by simp),
      eventually_all.mpr fun j => (hh j).eventually (by simp)] with y hy hyf hyg hyh
    exact ⟨hy, hyf.differentiableAt one_ne_zero, fun i => (hyg i).differentiableAt one_ne_zero,
      fun j => (hyh j).differentiableAt one_ne_zero⟩
  obtain ⟨r, hr, hb⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  obtain ⟨c, _, hc, hc₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let F := fun y => f y + halfSquaredDist x y
  let P := fun n y => c n * F y + violation g h y
  have hF (y) (hy : y ∈ closedBall x r) : ContinuousAt F y :=
    (hb hy).2.1.continuousAt.add (hasGradientAt_halfSquaredDist x y).continuousAt
  have hV (y) (hy : y ∈ closedBall x r) : ContinuousAt (violation g h) y :=
    (violation_derivative (hb hy).2.2.1 (hb hy).2.2.2).continuousAt
  have hmin (n : ℕ) : ∃ y ∈ closedBall x r, IsMinOn (P n) (closedBall x r) y :=
    (isCompact_closedBall x r).exists_isMinOn ⟨x, mem_closedBall_self hr.le⟩ fun y hy =>
      (((hF y hy).const_mul (c n)).add (hV y hy)).continuousWithinAt
  choose y hy hymin using hmin
  obtain ⟨z, hz, φ, hφ, ht⟩ := (isCompact_closedBall x r).tendsto_subseq hy
  have hcomp (n : ℕ) : c n * F (y n) + violation g h (y n) ≤ c n * f x := by
    simpa only [P, show F x = f x by simp [F, halfSquaredDist], violation_eq_zero.mpr hx, add_zero]
      using isMinOn_iff.mp (hymin n) x (mem_closedBall_self hr.le)
  have htz := (hF z hz).tendsto.comp ht
  have htc := hc₀.comp hφ.tendsto_atTop
  have hfeas : z ∈ feasibleSet g h := by
    have ht' := le_of_tendsto_of_tendsto ((htc.mul htz).add ((hV z hz).tendsto.comp ht))
      (htc.mul_const (f x)) (.of_forall fun n => hcomp (φ n))
    exact violation_eq_zero.mp (le_antisymm (by simpa using ht') (violation_nonneg _ _ _))
  have hzx : z = x := by
    have hle : F z ≤ f x := le_of_tendsto htz (.of_forall fun n =>
      le_of_mul_le_mul_left ((le_add_of_nonneg_right (violation_nonneg _ _ _)).trans
        (hcomp (φ n))) (hc _))
    unfold F halfSquaredDist at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
      (by linarith [(hb hz).1 hfeas]) (sq_nonneg _))))
  subst z
  let p := fun n => (c (φ n))⁻¹ • (fun i => 2 * max (g i (y (φ n))) 0,
    fun j => 2 * h j (y (φ n)))
  refine ⟨hx, y ∘ φ, p, ht, fun n i => mul_nonneg (inv_nonneg.mpr (hc _).le)
    (mul_nonneg zero_le_two (le_max_right _ _)), ?_, ?_⟩
  · intro i hi
    filter_upwards [((hg i).continuousAt.tendsto.comp ht).eventually_le_const hi] with n hn
    change g i (y (φ n)) ≤ 0 at hn
    simp [p, max_eq_right hn]
  · refine (show Tendsto (fun n => x - (y ∘ φ) n) atTop (𝓝 0) by simpa using ht.const_sub x).congr' ?_
    filter_upwards [ht.eventually (ball_mem_nhds x hr)] with n hn
    obtain ⟨_, df, dg, dh⟩ := hb (hy (φ n))
    exact (penalty_stationary df dg dh (hc _) ((hymin (φ n)).isLocalMin
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hn) ball_subset_closedBall))).symm

private theorem tendsto_gradient {y : ℕ → X} (hy : Tendsto y atTop (𝓝 x))
    (hf : ContDiffAt ℝ 1 f x) : Tendsto (fun n => gradient f (y n)) atTop (𝓝 (gradient f x)) :=
  ((InnerProductSpace.toDual ℝ X).symm.continuous.tendsto _).comp
    ((hf.continuousAt_fderiv one_ne_zero).tendsto.comp hy)

theorem AKKT.exists_fritzJohn (ha : AKKT f g h x) (hf : ContDiffAt ℝ 1 f x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    ∃ a μ ν, FritzJohn f g h x a μ ν := by
  obtain ⟨hx, y, p, hy, hn, hc, hs⟩ := ha
  let q := fun n => ((1 : ℝ), p n)
  let r := fun n => ‖q n‖⁻¹
  have hr (n : ℕ) : 0 ≤ r n := inv_nonneg.mpr (norm_nonneg _)
  have hq (n : ℕ) : r n • q n ∈ sphere (0 : ℝ × (ι → ℝ) × (κ → ℝ)) 1 := by
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm (𝕜 := ℝ) (by simp [q])
  obtain ⟨⟨a, μ, ν⟩, hu, φ, hφ, ht⟩ := (isCompact_sphere 0 1).tendsto_subseq hq
  have ha : Tendsto (fun n => r (φ n)) atTop (𝓝 a) := by
    simpa [Function.comp_def, q] using ht.fst_nhds
  have hμ (i : ι) : Tendsto (fun n => r (φ n) * (p (φ n)).1 i) atTop (𝓝 (μ i)) :=
    (tendsto_pi_nhds.mp ht.snd_nhds.fst_nhds) i
  have hν (j : κ) : Tendsto (fun n => r (φ n) * (p (φ n)).2 j) atTop (𝓝 (ν j)) :=
    (tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds) j
  refine ⟨a, μ, ν, hx, ge_of_tendsto ha (.of_forall fun _ => hr _),
    fun i => ge_of_tendsto (hμ i) (.of_forall fun _ => mul_nonneg (hr _) (hn _ i)), ?_, ?_, ?_⟩
  · intro i
    rcases (hx.1 i).eq_or_lt with hi | hi
    · exact mul_eq_zero_of_right _ hi
    · have hz : μ i = 0 := tendsto_nhds_unique (hμ i) (tendsto_const_nhds.congr' (by
        filter_upwards [hφ.tendsto_atTop.eventually (hc i hi)] with n hzero
        rw [hzero, mul_zero]))
      exact mul_eq_zero_of_left hz _
  · have hy' := hy.comp hφ.tendsto_atTop
    have hlim := ((ha.smul (tendsto_gradient hy' hf)).add
      (tendsto_finsetSum Finset.univ fun i _ => (hμ i).smul (tendsto_gradient hy' (hg i)))).add
      (tendsto_finsetSum Finset.univ fun j _ => (hν j).smul (tendsto_gradient hy' (hh j)))
    have hz := ha.smul (hs.comp hφ.tendsto_atTop)
    rw [smul_zero] at hz
    apply tendsto_nhds_unique hlim
    simpa only [Function.comp_def, multiplierMap_apply, smul_add, Finset.smul_sum, mul_smul,
      add_assoc] using hz
  · by_contra! hzero
    rw [mem_sphere_zero_iff_norm, hzero.1, hzero.2] at hu
    exact zero_ne_one ((norm_zero : ‖(0 : ℝ × (ι → ℝ) × (κ → ℝ))‖ = 0).symm.trans hu)

theorem AKKT.exists_kkt (ha : AKKT f g h x) (hq : MFCQ g h x) (hf : ContDiffAt ℝ 1 f x)
    (hg : ∀ i, ContDiffAt ℝ 1 (g i) x) (hh : ∀ j, ContDiffAt ℝ 1 (h j) x) :
    ∃ μ ν, KKT f g h x μ ν := by
  obtain ⟨a, μ, ν, hj⟩ := ha.exists_fritzJohn hf hg hh
  exact ⟨_, _, hj.kkt (hj.objective_pos hq)⟩

end Optimlib.NLP
