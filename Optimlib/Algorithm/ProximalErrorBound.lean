module

public import Optimlib.Algorithm.ProximalPL
public import Optimlib.Variational.SubdiffErrorBound

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H]

def HasCompositeQuadraticGrowth (f : H → ℝ) (g : H → EReal) (p : H) (α c : ℝ) : Prop :=
  p ∈ minimizers (compositeValue f g) (effectiveDomain g) ∧
    ∀ x ∈ compositeSublevel f g c,
      α * infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / 2 ≤
        compositeValue f g x - compositeValue f g p

variable {f : H → ℝ} {g : H → EReal} {p x : H} {α c κ : ℝ}

theorem hasLocalQuadraticGrowth_compositeObjective_iff (hg : IsProperFunction g) :
    HasLocalQuadraticGrowth (compositeObjective f g) p α ↔
      p ∈ minimizers (compositeValue f g) (effectiveDomain g) ∧ 0 < α ∧
      ∃ r > 0, ∀ x, dist x p < r → x ∈ effectiveDomain g →
        α * infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / 2 ≤
          compositeValue f g x - compositeValue f g p := by
  have he : {y | IsMinOn (compositeObjective f g) univ y} =
      minimizers (compositeValue f g) (effectiveDomain g) :=
    Set.ext fun _ => isMinOn_compositeObjective_iff hg
  rw [HasLocalQuadraticGrowth, isMinOn_compositeObjective_iff hg, he]
  refine and_congr_right fun hp => and_congr_right fun _ => exists_congr fun r =>
    and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => ?_
  by_cases hx : x ∈ effectiveDomain g
  · rw [imp_iff_right hx, compositeObjective_eq_coe_compositeValue hg hp.1,
      compositeObjective_eq_coe_compositeValue hg hx, ← EReal.coe_add, EReal.coe_le_coe_iff,
      le_sub_iff_add_le']
  · have he : g x = ⊤ := not_ne_iff.mp hx
    simp [hx, compositeObjective, he]

variable [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

def HasLuoTsengErrorBound (f : H → ℝ) (g : H → EReal) (t κ η c : ℝ) : Prop :=
  (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty ∧
    ∀ x ∈ compositeSublevel f g c, ‖gradientMapping f g t x‖ ≤ η →
      infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ≤
        κ * ‖gradientMapping f g t x‖

variable {L : ℝ≥0} {t η μ : ℝ} {u : ℕ → H}

section

variable (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hc hd hg hgc hgl ht

theorem metricSubregularAt_gradientMapping_iff :
    MetricSubregularAt (fun x => {gradientMapping f g t x}) p 0 κ ↔
      p ∈ minimizers (compositeValue f g) (effectiveDomain g) ∧ 0 < κ ∧
      ∃ r > 0, ∀ x, dist x p < r →
        infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ≤
          κ * ‖gradientMapping f g t x‖ := by
  have hf (y : H) : (0 : H) ∈ ({gradientMapping f g t y} : Set H) ↔
      y ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
    rw [mem_singleton_iff, eq_comm, gradientMapping_eq_zero_iff hc hd hg hgc hgl ht]
  have he : {y | (0 : H) ∈ ({gradientMapping f g t y} : Set H)} =
      minimizers (compositeValue f g) (effectiveDomain g) := Set.ext hf
  rw [MetricSubregularAt, hf, he]
  refine and_congr_right fun hp => and_congr_right fun hκ => exists_congr fun r =>
    and_congr_right fun _ => forall_congr' fun x => forall_congr' fun _ => ?_
  rw [infEDist_singleton, edist_dist, dist_zero_left, ← ENNReal.ofReal_mul hκ.le,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (norm_nonneg _)), infDist,
    ENNReal.ofReal_toReal (infEDist_ne_top ⟨p, hp⟩)]

theorem HasCompositeQuadraticGrowth.proximalPLOn
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α) :
    HasProximalPLOn f g t (compositeValue f g p) (min 1 (α * t / 2) / (2 * t))
      (compositeSublevel f g c) := by
  intro x hx hx'
  let S := minimizers (compositeValue f g) (effectiveDomain g)
  let s := min 1 (α * t / 2)
  have hs : 0 < s := by unfold s; positivity
  have hs' : s ≤ 1 := min_le_left _ _
  obtain ⟨y, hy, he⟩ := exists_nearest_composite_minimizer hd.continuous hg hgl ⟨p, hq.1⟩ x
  let z := (1 - s) • x + s • y
  have hconv := convexOn_compositeValue hc hg hgc
  have hz : z ∈ effectiveDomain g :=
    hconv.1 hx' hy.1 (sub_nonneg.mpr hs') hs.le (sub_add_cancel 1 s)
  have hseg : compositeValue f g z ≤
      (1 - s) * compositeValue f g x + s * compositeValue f g p := by
    rw [← eq_of_mem_minimizers hy hq.1]
    exact hconv.2 hx' hy.1 (sub_nonneg.mpr hs') hs.le (sub_add_cancel 1 s)
  have hmodel : proximalModel f g t x (proximalGradientStep f g t x) ≤
      compositeValue f g z + ‖z - x‖ ^ 2 / (2 * t) := by
    have h := proximalModel_proximalGradientStep_le (f := f) hg hgc hgl ht x hz
    refine (le_of_add_le_of_nonneg_left h (by positivity)).trans ?_
    unfold proximalModel compositeValue
    linarith only [add_inner_gradient_le_of_convexOn hc (mem_univ x) (mem_univ z) (hd x)]
  have hdist : ‖z - x‖ ^ 2 = s ^ 2 * infDist x S ^ 2 := by
    have h : z - x = s • (y - x) := by
      unfold z
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [h, norm_smul, Real.norm_of_nonneg hs.le, mul_pow, he, dist_eq_norm, norm_sub_rev y x]
  have hquad : ‖z - x‖ ^ 2 / (2 * t) ≤
      s / 2 * (compositeValue f g x - compositeValue f g p) := by
    rw [hdist, div_le_iff₀ (by positivity)]
    have hsα : s ≤ α * t / 2 := min_le_right _ _
    linarith only [mul_le_mul_of_nonneg_right hsα (show 0 ≤ s * infDist x S ^ 2 by positivity),
      mul_le_mul_of_nonneg_left (hq.2 x hx) (show 0 ≤ s * t by positivity)]
  rw [proximalModelDecrease]
  field_simp
  linarith only [hmodel, hquad, hseg]

include hlip hLt

private theorem infDist_le_of_step_growth
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hα : 0 < α)
    (h : α * infDist (proximalGradientStep f g t x)
      (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / 2 ≤
        compositeValue f g (proximalGradientStep f g t x) - compositeValue f g p) :
    infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ≤
      (t + 2 / α) * ‖gradientMapping f g t x‖ := by
  let S := minimizers (compositeValue f g) (effectiveDomain g)
  let b := proximalGradientStep f g t x
  let v := gradientMapping f g t x + gradient f b - gradient f x
  obtain ⟨y, hy, he⟩ := exists_nearest_composite_minimizer hd.continuous hg hgl ⟨p, hp⟩ b
  have hv := (gradientMapping_mem_convexSubdiff_compositeObjective hc hd hg hgc hgl ht x).2.2 y
  rw [compositeObjective_eq_coe_compositeValue hg (proximalGradientStep_mem hg hgc hgl ht x),
    compositeObjective_eq_coe_compositeValue hg hy.1, ← EReal.coe_add, EReal.coe_le_coe_iff,
    eq_of_mem_minimizers hy hp, ← neg_sub b y, inner_neg_right] at hv
  have hgap : compositeValue f g b - compositeValue f g p ≤
      ‖gradientMapping f g t x‖ * infDist b S := by
    rw [he, dist_eq_norm]
    refine le_trans (b := ⟪v, b - y⟫) ?_ ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradientMapping_add_gradient_sub_le hc hd hlip ht hLt x)
        (norm_nonneg _)))
    unfold v b
    linarith only [hv]
  have hb : infDist b S ≤ 2 / α * ‖gradientMapping f g t x‖ := by
    rcases (infDist_nonneg (x := b) (s := S)).eq_or_lt with hz | hz
    · rw [← hz]
      positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hα]
    apply le_of_mul_le_mul_right _ hz
    linarith only [h.trans hgap]
  refine (infDist_le_infDist_add_dist (y := b)).trans ?_
  rw [dist_eq_norm, sub_proximalGradientStep_eq_smul_gradientMapping ht, norm_smul,
    Real.norm_of_nonneg ht.le, add_mul, add_comm]
  exact add_le_add le_rfl hb

theorem HasCompositeQuadraticGrowth.luoTsengErrorBound
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α) (η : ℝ) :
    HasLuoTsengErrorBound f g t (t + 2 / α) η c := by
  refine ⟨⟨p, hq.1⟩, fun x hx _ => infDist_le_of_step_growth hc hd hlip hg hgc hgl ht hLt
    hq.1 hα (hq.2 _ ?_)⟩
  exact proximalGradientStep_mem_compositeSublevel hd hlip hg hgc hgl ht hLt hx

theorem HasLocalQuadraticGrowth.metricSubregularAt_gradientMapping
    (hq : HasLocalQuadraticGrowth (compositeObjective f g) p α) :
    MetricSubregularAt (fun x => {gradientMapping f g t x}) p 0 (t + 2 / α) := by
  obtain ⟨hp, hα, r, hr, hb⟩ := (hasLocalQuadraticGrowth_compositeObjective_iff hg).mp hq
  rw [metricSubregularAt_gradientMapping_iff hc hd hg hgc hgl ht]
  refine ⟨hp, by positivity, r, hr, fun x hx =>
    infDist_le_of_step_growth hc hd hlip hg hgc hgl ht hLt hp hα
      (hb _ ?_ (proximalGradientStep_mem hg hgc hgl ht x))⟩
  have h := (isAveraged_proximalGradientStep hc hd hlip hg hgc hgl ht hLt).lipschitz.dist_le_mul x p
  rw [(proximalGradientStep_eq_self_iff hc hd hg hgc hgl ht p).mpr hp, NNReal.coe_one,
    one_mul] at h
  exact h.trans_lt hx

private theorem gradientMapping_sq_le_gap
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hx : x ∈ effectiveDomain g) :
    t * ‖gradientMapping f g t x‖ ^ 2 / 2 ≤ compositeValue f g x - compositeValue f g p :=
  (gradientMapping_descent hc hd hlip hg hgc hgl ht hLt hx).trans
    (sub_le_sub_left (hp.2 (proximalGradientStep_mem hg hgc hgl ht x)) _)

private theorem growth_of_residual_bound
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hx : x ∈ effectiveDomain g)
    (hκ : 0 < κ) (hb : infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ≤
      κ * ‖gradientMapping f g t x‖) :
    t / κ ^ 2 * infDist x (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 / 2 ≤
      compositeValue f g x - compositeValue f g p := by
  refine le_trans ?_ (gradientMapping_sq_le_gap hc hd hlip hg hgc hgl ht hLt hp hx)
  have hs := pow_le_pow_left₀ infDist_nonneg hb 2
  rw [mul_pow] at hs
  field_simp
  exact hs

theorem HasLuoTsengErrorBound.compositeQuadraticGrowth
    (hb : HasLuoTsengErrorBound f g t κ η c)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hκ : 0 < κ) (hη : 0 < η) :
    HasCompositeQuadraticGrowth f g p (t / κ ^ 2)
      (min c (compositeValue f g p + t * η ^ 2 / 2)) := by
  refine ⟨hp, fun x hx => growth_of_residual_bound hc hd hlip hg hgc hgl ht hLt hp hx.1 hκ
    (hb.2 x ⟨hx.1, (le_min_iff.mp hx.2).1⟩ ?_)⟩
  apply le_of_sq_le_sq _ hη.le
  apply le_of_mul_le_mul_left _ ht
  linarith only [gradientMapping_sq_le_gap hc hd hlip hg hgc hgl ht hLt hp hx.1,
    (le_min_iff.mp hx.2).2]

theorem MetricSubregularAt.hasLocalQuadraticGrowth_compositeObjective
    (hb : MetricSubregularAt (fun x => {gradientMapping f g t x}) p 0 κ) :
    HasLocalQuadraticGrowth (compositeObjective f g) p (t / κ ^ 2) := by
  obtain ⟨hp, hκ, r, hr, h⟩ := (metricSubregularAt_gradientMapping_iff hc hd hg hgc hgl ht).mp hb
  rw [hasLocalQuadraticGrowth_compositeObjective_iff hg]
  exact ⟨hp, by positivity, r, hr, fun x hx hx' =>
    growth_of_residual_bound hc hd hlip hg hgc hgl ht hLt hp hx' hκ (h x hx)⟩

theorem exists_metricSubregularAt_gradientMapping_iff :
    (∃ κ, MetricSubregularAt (fun x => {gradientMapping f g t x}) p 0 κ) ↔
      ∃ κ, MetricSubregularAt (convexSubdiff (compositeObjective f g)) p 0 κ := by
  rw [← exists_hasLocalQuadraticGrowth_iff_metricSubregularAt
    (isProperFunction_compositeObjective hg) (convex_realEpigraph_compositeObjective hc hg hgc)
    (lowerSemicontinuous_compositeObjective hd.continuous hgl)]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨_, h.hasLocalQuadraticGrowth_compositeObjective hc hd hlip hg hgc hgl ht hLt⟩
  · rintro ⟨_, h⟩
    exact ⟨_, h.metricSubregularAt_gradientMapping hc hd hlip hg hgc hgl ht hLt⟩

theorem HasCompositeQuadraticGrowth.proximalGradient_gap_le
    (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α)
    (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) (k : ℕ) :
    compositeValue f g (u k) - compositeValue f g p ≤
      (1 - min 1 (α * t / 2) / 2) ^ k * (compositeValue f g (u 0) - compositeValue f g p) := by
  have htμ : t * (min 1 (α * t / 2) / (2 * t)) = min 1 (α * t / 2) / 2 := by field_simp
  have hμ : t * (min 1 (α * t / 2) / (2 * t)) ∈ Ioc (0 : ℝ) 1 := by
    rw [htμ]
    exact ⟨by positivity, by linarith only [min_le_left 1 (α * t / 2)]⟩
  rw [← htμ]
  exact (hq.proximalPLOn hc hd hg hgc hgl ht hα).proximalGradient_gap_le hd hlip hg hgc hgl
    ht hLt hμ hx hstep k

theorem HasProximalPLOn.proximalGradient_dist_le
    (hpl : HasProximalPLOn f g t (compositeValue f g p) μ (compositeSublevel f g c))
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
    (hμ : t * μ ∈ Ioc (0 : ℝ) 1) (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) :
    ∃ y ∈ minimizers (compositeValue f g) (effectiveDomain g), Tendsto u atTop (𝓝 y) ∧
      ∀ k : ℕ, dist (u k) y ≤
        Real.sqrt (2 * t * (compositeValue f g (u 0) - compositeValue f g p)) *
          Real.sqrt (1 - t * μ) ^ k / (1 - Real.sqrt (1 - t * μ)) := by
  let q := 1 - t * μ
  let C := Real.sqrt (2 * t * (compositeValue f g (u 0) - compositeValue f g p))
  have hq : 0 ≤ q := sub_nonneg.mpr hμ.2
  have hr : Real.sqrt q < 1 := (Real.sqrt_lt' one_pos).mpr
    (by simpa only [one_pow] using (sub_lt_self (1 : ℝ) hμ.1))
  have hgap := hpl.proximalGradient_gap_le hd hlip hg hgc hgl ht hLt hμ hx hstep
  have hs (i : ℕ) : dist (u i) (u (i + 1)) ≤ C * Real.sqrt q ^ i := by
    have hi := proximalGradient_mem_compositeSublevel hd hlip hg hgc hgl ht hLt hx hstep i
    have h := (gradientMapping_sq_le_gap hc hd hlip hg hgc hgl ht hLt hp hi.1).trans (hgap i)
    have h0 := sub_nonneg.mpr (isMinOn_iff.mp hp.2 (u 0) hx.1)
    apply le_of_sq_le_sq _ (by unfold C; positivity)
    unfold C
    rw [hstep, dist_eq_norm, sub_proximalGradientStep_eq_smul_gradientMapping ht, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow, mul_pow, ← pow_mul, mul_comm i, pow_mul,
      Real.sq_sqrt hq, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h ht.le]
  obtain ⟨y, hy, hlim⟩ := proximalGradient_tendsto hc hd hlip hg hgc hgl ht hLt ⟨p, hp⟩ hstep
  exact ⟨y, hy, hlim, dist_le_of_le_geometric_of_tendsto _ _ hr hs hlim⟩

theorem HasProximalPLOn.compositeQuadraticGrowth
    (hpl : HasProximalPLOn f g t (compositeValue f g p) μ (compositeSublevel f g c))
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hμ : t * μ ∈ Ioc (0 : ℝ) 1) :
    HasCompositeQuadraticGrowth f g p ((1 - Real.sqrt (1 - t * μ)) ^ 2 / t) c := by
  refine ⟨hp, fun x hx => ?_⟩
  let v := fun i : ℕ => (proximalGradientStep f g t)^[i] x
  have hstep (i : ℕ) : v (i + 1) = proximalGradientStep f g t (v i) :=
    Function.iterate_succ_apply' _ _ _
  obtain ⟨y, hy, _, hdist⟩ := hpl.proximalGradient_dist_le hc hd hlip hg hgc hgl ht hLt hp hμ
    (u := v) hx hstep
  have hr : 0 < 1 - Real.sqrt (1 - t * μ) := sub_pos.mpr
    ((Real.sqrt_lt' one_pos).mpr (by simpa only [one_pow] using (sub_lt_self (1 : ℝ) hμ.1)))
  have h0 := hdist 0
  rw [pow_zero, mul_one] at h0
  have h := (le_div_iff₀ hr).mp ((infDist_le_dist_of_mem hy).trans h0)
  have hs := pow_le_pow_left₀ (mul_nonneg infDist_nonneg hr.le) h 2
  have he : 0 ≤ compositeValue f g (v 0) - compositeValue f g p := sub_nonneg.mpr (hp.2 hx.1)
  rw [Real.sq_sqrt (by positivity), show v 0 = x from rfl] at hs
  field_simp
  linarith only [hs]

end

end Optimlib
