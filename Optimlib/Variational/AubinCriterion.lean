/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Variational.AubinNormal

/-!
# The Aubin criterion and exact modulus

On a locally closed graph in finite dimensions, absence of nonzero horizontal limiting
normals characterizes the Aubin property. The outer norm of the limiting coderivative
is the exact modulus (Rockafellar and Wets, Theorem 9.40).

Minimize a weighted sum of an input distance and a smoothed output distance on a compact
piece of the graph. A quadratic estimate gives a forbidden regular normal unless the
minimizer has the prescribed input. Compactness removes the smoothing error.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric
open scoped Topology ENNReal RealInnerProductSpace

namespace Optimlib

/-- The inequality from squaring the difference of two smoothed norms. This works for
both the input term (`c = 0`) and the output term (`c = δ²`). -/
private theorem smoothed_norm_estimate {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (x z a : H) {A B c L : ℝ} (hA : 0 < A) (hL : 0 ≤ L)
    (hx : A ^ 2 = ‖x - a‖ ^ 2 + c) (hz : B ^ 2 = ‖z - a‖ ^ 2 + c) :
    ⟪(-(L / A)) • (x - a), z - x⟫ ≤ L * (A - B) + L / A * ‖z - x‖ ^ 2 := by
  have he := norm_add_sq_real (x - a) (z - x)
  rw [show x - a + (z - x) = z - a by abel] at he
  have hb : -⟪x - a, z - x⟫ ≤ A * (A - B) + ‖z - x‖ ^ 2 := by
    nlinarith [sq_nonneg (A - B), sq_nonneg ‖z - x‖]
  have h := mul_le_mul_of_nonneg_left hb (div_nonneg hL hA.le)
  rw [mul_add, ← mul_assoc _ A, div_mul_cancel₀ _ hA.ne', mul_neg] at h
  rwa [real_inner_smul_left, neg_mul]

/-- A quadratic upper error is enough for Fréchet normality. -/
private theorem regularNormal_of_quadratic {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {S : Set H} {p w : H} {C : ℝ} (hp : p ∈ S) (hC : 0 < C)
    (h : ∀ q ∈ S, ⟪w, q - p⟫ ≤ C * ‖q - p‖ ^ 2) : w ∈ regularNormalConeAt S p := by
  refine ⟨hp, fun ε hε => ?_⟩
  filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds p (div_pos hε hC))] with q hq hd
  rw [mem_ball, dist_eq_norm, lt_div_iff₀ hC, mul_comm] at hd
  apply (h q hq).trans
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable {F : X → Set Y} {x : X} {y : Y} {K : ℝ}

private noncomputable def graphPenalty (K δ : ℝ) (a : X) (b : Y) (p : WithLp 2 (X × Y)) : ℝ :=
  K * dist p.fst a + √(dist p.snd b ^ 2 + δ ^ 2)

/-- At a minimizer with the wrong input, the negative gradient has input norm `K`
and output norm at most one. -/
private theorem graphPenalty_normal {S : Set (WithLp 2 (X × Y))} {p : WithLp 2 (X × Y)}
    {a : X} {b : Y} {δ : ℝ} (hk : 0 < K) (hδ : 0 < δ) (hp : p ∈ S)
    (hmin : IsMinOn (graphPenalty K δ a b) S p) (hne : p.fst ≠ a) :
    ∃ w ∈ regularNormalConeAt S p, ‖w.fst‖ = K ∧ ‖w.snd‖ ≤ 1 := by
  let A := dist p.fst a
  let B := √(dist p.snd b ^ 2 + δ ^ 2)
  have hA : 0 < A := dist_pos.mpr hne
  have hB : 0 < B := by unfold B; positivity
  let w := WithLp.toLp 2 ((-(K / A)) • (p.fst - a), (-(1 / B)) • (p.snd - b))
  refine ⟨w, ?_, ?_, ?_⟩
  · refine regularNormal_of_quadratic (C := K / A + 1 / B) hp (by positivity) fun q hq => ?_
    have hi := smoothed_norm_estimate p.fst q.fst a hA hk.le (c := 0) (B := dist q.fst a)
      (by simp [A, dist_eq_norm]) (by simp [dist_eq_norm])
    have ho := smoothed_norm_estimate p.snd q.snd b hB zero_le_one (c := δ ^ 2)
      (B := √(dist q.snd b ^ 2 + δ ^ 2))
      (by unfold B; rw [Real.sq_sqrt (by positivity), dist_eq_norm])
      (by rw [Real.sq_sqrt (by positivity), dist_eq_norm])
    have hf : ‖q.fst - p.fst‖ ≤ ‖q - p‖ := WithLp.norm_fst_le X (q - p)
    have hs : ‖q.snd - p.snd‖ ≤ ‖q - p‖ := WithLp.norm_snd_le X (q - p)
    have hf' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hf 2) (div_pos hk hA).le
    have hs' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hs 2)
      (one_div_pos.mpr hB).le
    have hm : K * A + B ≤ K * dist q.fst a + √(dist q.snd b ^ 2 + δ ^ 2) := hmin hq
    rw [WithLp.prod_inner_apply]
    change ⟪(-(K / A)) • (p.fst - a), q.fst - p.fst⟫ +
      ⟪(-(1 / B)) • (p.snd - b), q.snd - p.snd⟫ ≤ _
    linarith
  · change ‖(-(K / A)) • (p.fst - a)‖ = K
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (div_pos hk hA).le, ← dist_eq_norm]
    exact div_mul_cancel₀ _ hA.ne'
  · change ‖(-(1 / B)) • (p.snd - b)‖ ≤ 1
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (one_div_pos.mpr hB).le, ← dist_eq_norm,
      div_mul_eq_mul_div, one_mul, div_le_one hB]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

/-- Send the positive tolerance to zero while retaining the prescribed coordinate. -/
private theorem compact_remove_tolerance {P Z : Type*} [MetricSpace P] [MetricSpace Z]
    {S : Set P} {f : P → Z} {g : P → ℝ} {a : Z} {D : ℝ} (hc : IsCompact S)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ p ∈ S, f p = a ∧ g p ≤ D + δ) :
    ∃ p ∈ S, f p = a ∧ g p ≤ D := by
  obtain ⟨δ, hδ, hw⟩ := exists_seq_forall_of_frequently h.frequently
  choose p hp he hb using hw
  obtain ⟨q, hq, φ, hφ, ht⟩ := hc.tendsto_subseq hp
  refine ⟨q, hq, tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto q).comp ht)
    tendsto_const_nhds (.of_forall fun n => he (φ n)), ?_⟩
  have hd := ((tendsto_nhdsWithin_iff.mp hδ).1.comp hφ.tendsto_atTop).const_add D
  rw [add_zero] at hd
  exact le_of_tendsto_of_tendsto ((hg.tendsto q).comp ht) hd (.of_forall fun n => hb (φ n))

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- Every strict upper bound on the coderivative norm is a local Aubin constant. The
compact graph used in the proof is just a truncation around the reference point. -/
theorem aubinWithAt_of_limitingCoderivativeNorm_lt (hy : y ∈ F x)
    (hc : IsLocallyClosedAt (setValuedGraph F) (WithLp.toLp 2 (x, y)))
    (hK : limitingCoderivativeNorm F x y < ENNReal.ofReal K) : AubinWithAt F x y K := by
  let z := WithLp.toLp 2 (x, y)
  have hk := ENNReal.ofReal_pos.mp (zero_le.trans_lt hK)
  obtain ⟨r, hr, ht⟩ := exists_isCompact_inter_closedBall hc
  obtain ⟨s, hs, hstrict⟩ := Metric.eventually_nhds_iff.mp
    (eventually_norm_lt_of_limitingCoderivativeNorm_lt hy hK)
  have hpos : 0 < 5 + 3 * K := by positivity
  obtain ⟨ρ, hρ, hsize⟩ := exists_between (div_pos (lt_min hr hs) hpos)
  obtain ⟨hρr, hρs⟩ := lt_min_iff.mp ((lt_div_iff₀ hpos).mp hsize)
  refine ⟨hy, hk.le, ρ, hρ, fun a a' b ha ha' hb hba => ?_⟩
  let T := setValuedGraph F ∩ closedBall z r
  have hstart : WithLp.toLp 2 (a, b) ∈ T := by
    refine ⟨hba, mem_closedBall.mpr ((prodL2_dist_le _ _).trans ?_)⟩
    change dist a x + dist b y ≤ r
    nlinarith
  suffices ∃ p ∈ T, p.fst = a' ∧ dist b p.snd ≤ K * dist a a' by
    obtain ⟨p, hp, he, hd⟩ := this
    exact ⟨p.snd, he ▸ show p.snd ∈ F p.fst from hp.1, hd⟩
  apply compact_remove_tolerance ht (WithLp.continuous_fst 2 X Y)
    (continuous_const.dist (WithLp.continuous_snd 2 X Y))
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (mul_pos hk hρ)).filter_mono nhdsWithin_le_nhds] with δ hδ hsmall
  change 0 < δ at hδ
  have hcont : Continuous (graphPenalty K δ a' b) :=
    (continuous_const.mul ((WithLp.continuous_fst 2 X Y).dist continuous_const)).add
      ((((WithLp.continuous_snd 2 X Y).dist continuous_const).pow 2).add continuous_const).sqrt
  obtain ⟨p, hp, hm⟩ := ht.exists_isMinOn ⟨_, hstart⟩ hcont.continuousOn
  have hcmp : K * dist p.fst a' + √(dist p.snd b ^ 2 + δ ^ 2) ≤ K * dist a a' + δ := by
    simpa [graphPenalty, Real.sqrt_sq hδ.le] using hm hstart
  have hdist : dist p.snd b ≤ √(dist p.snd b ^ 2 + δ ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hi : K * dist p.fst a' + dist p.snd b ≤ K * dist a a' + δ := by linarith
  have hnonneg : 0 ≤ K * dist p.fst a' := by positivity
  refine ⟨p, hp, ?_, by rw [dist_comm]; linarith⟩
  -- Comparison with the starting point keeps the minimizer off the truncation boundary.
  have hnear : dist p z ≤ ρ * (5 + 3 * K) := by
    have hbound : K * dist p.fst a' + dist p.snd b < K * (3 * ρ) := by
      have hstep : dist a a' < 2 * ρ := by linarith [dist_triangle_right a a' x]
      linarith [mul_lt_mul_of_pos_left hstep hk]
    have hin : dist p.fst a' ≤ 3 * ρ := by
      apply le_of_mul_le_mul_left _ hk
      linarith [dist_nonneg (x := p.snd) (y := b)]
    have hout : dist p.snd b ≤ K * (3 * ρ) := by linarith
    apply (prodL2_dist_le p z).trans
    change dist p.fst x + dist p.snd y ≤ _
    linarith [dist_triangle p.fst a' x, dist_triangle p.snd b y]
  by_contra hne
  obtain ⟨w, hw, hf, ho⟩ := graphPenalty_normal hk hδ hp hm hne
  rw [regularNormalConeAt_inter_closedBall _ (mem_ball.mpr (hnear.trans_lt hρr))] at hw
  have hw₀ : w ≠ 0 := by rintro rfl; simp [hk.ne] at hf
  have hlt := hstrict (hnear.trans_lt hρs) w
    (regularNormalConeAt_subset_limitingNormalConeAt _ _ hw) hw₀
  exact hlt.not_ge ((mul_le_of_le_one_right hk.le ho).trans hf.ge)

/-- Rockafellar–Wets 9.40: the zero direction detects the Aubin property. -/
theorem aubinAt_iff_limitingCoderivative_zero (hy : y ∈ F x)
    (hc : IsLocallyClosedAt (setValuedGraph F) (WithLp.toLp 2 (x, y))) :
    AubinAt F x y ↔ limitingCoderivative F x y 0 = {0} := by
  refine ⟨AubinAt.limitingCoderivative_zero, fun hz => ?_⟩
  obtain ⟨K, _, hK, _⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (limitingCoderivativeNorm_lt_top_of_zero hz)
  exact ⟨K, aubinWithAt_of_limitingCoderivativeNorm_lt hy hc hK⟩

/-- The exact modulus is the coderivative norm, including the case `∞`. This equality
does not assert that the infimum of the local constants is admissible. -/
theorem aubinModulus_eq_limitingCoderivativeNorm (hy : y ∈ F x)
    (hc : IsLocallyClosedAt (setValuedGraph F) (WithLp.toLp 2 (x, y))) :
    aubinModulus F x y = limitingCoderivativeNorm F x y := by
  refine le_antisymm ?_ limitingCoderivativeNorm_le_aubinModulus
  by_contra! h
  obtain ⟨K, _, hK, hlt⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  exact hlt.not_ge (aubinWithAt_of_limitingCoderivativeNorm_lt hy hc hK).aubinModulus_le

/-- At a locally closed graph point one can keep the exact positive constant when
passing from metric regularity to inverse witnesses. -/
theorem metricRegularAt_iff_aubinWithAt_inverse (hk : 0 < K)
    (hc : IsLocallyClosedAt (setValuedGraph F) (WithLp.toLp 2 (x, y))) :
    MetricRegularAt F x y K ↔ AubinWithAt (fun b => {a | b ∈ F a}) y x K := by
  refine ⟨?_, fun h => h.metricRegularAt_inverse hk⟩
  rintro ⟨hy, _, r, hr, hreg⟩
  obtain ⟨s, hs, ht⟩ := exists_isCompact_inter_closedBall hc
  have hpos : 0 < 3 + 2 * K := by positivity
  obtain ⟨ρ, hρ, hsize⟩ := exists_between (lt_min hr (div_pos hs hpos))
  obtain ⟨hρr, hρs⟩ := lt_min_iff.mp hsize
  rw [lt_div_iff₀ hpos] at hρs
  refine ⟨hy, hk.le, ρ, hρ, fun b b' a hb hb' ha hba => ?_⟩
  let T := setValuedGraph F ∩ closedBall (WithLp.toLp 2 (x, y)) s
  suffices ∃ p ∈ T, p.snd = b' ∧ dist a p.fst ≤ K * dist b b' by
    obtain ⟨p, hp, he, hd⟩ := this
    exact ⟨p.fst, he ▸ show p.snd ∈ F p.fst from hp.1, hd⟩
  apply compact_remove_tolerance ht (WithLp.continuous_snd 2 X Y)
    (continuous_const.dist (WithLp.continuous_fst 2 X Y))
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds]
    with δ hδ hsmall
  change 0 < δ at hδ
  have hp : 0 < K * dist b b' + δ := by positivity
  have hlt : infEDist a {z | b' ∈ F z} < ENNReal.ofReal (K * dist b b' + δ) := by
    calc
      _ ≤ ENNReal.ofReal K * infEDist b' (F a) := hreg a b' (ha.trans hρr) (hb'.trans hρr)
      _ ≤ ENNReal.ofReal K * edist b' b :=
        mul_le_mul_of_nonneg_left (infEDist_le_edist_of_mem hba) zero_le
      _ < _ := by
        rw [edist_comm, edist_dist, ← ENNReal.ofReal_mul hk.le, ENNReal.ofReal_lt_ofReal_iff hp]
        exact lt_add_of_pos_right _ hδ
  obtain ⟨a', ha', hd⟩ := infEDist_lt_iff.mp hlt
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hp] at hd
  refine ⟨WithLp.toLp 2 (a', b'), ⟨ha', mem_closedBall.mpr ((prodL2_dist_le _ _).trans ?_)⟩,
    rfl, hd.le⟩
  change dist a' x + dist b' y ≤ s
  have hstep : dist b b' < 2 * ρ := by linarith [dist_triangle_right b b' y]
  linarith [mul_lt_mul_of_pos_left hstep hk, dist_triangle_left a' x a]

end Optimlib
