module

public import Optimlib.Algorithm.GradientMapping
public import Optimlib.Analysis.RestrictedGrowth
public import Optimlib.Duality.GapSafe
import Optimlib.Problem.QuadraticControl

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology NNReal RealInnerProductSpace

namespace Optimlib

noncomputable def identifiedFactor (α t : ℝ) : ℝ := (1 + α * t / 4)⁻¹

theorem identifiedFactor_mem_Ioo {α t : ℝ} (hα : 0 < α) (ht : 0 < t) :
    identifiedFactor α t ∈ Ioo (0 : ℝ) 1 := by
  unfold identifiedFactor
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))⟩

def IdentifiedRateFrom {H : Type*} [MetricSpace H] (F : H → ℝ) (x : ℕ → H)
    (p : H) (α t : ℝ) (N : ℕ) : Prop :=
  ∀ n : ℕ, F (x (N + n)) - F p ≤ identifiedFactor α t ^ n * (F (x N) - F p) ∧
    dist (x (N + n)) p ≤ Real.sqrt (identifiedFactor α t) ^ n *
      Real.sqrt (2 * (F (x N) - F p) / α)

section Rate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {g : H → EReal} {L : ℝ≥0} {p : H} {t α : ℝ} {M : Set H}
  (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f)
  (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
  (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hc hd hlip hg hgc hgl ht hLt

theorem proximalGradient_identified_step_le {y : H} (hy : y ∈ effectiveDomain g)
    (hp : p ∈ effectiveDomain g) (hα : 0 < α)
    (hq : α * ‖proximalGradientStep f g t y - p‖ ^ 2 / 2 ≤
      compositeValue f g (proximalGradientStep f g t y) - compositeValue f g p) :
    compositeValue f g (proximalGradientStep f g t y) - compositeValue f g p ≤
      identifiedFactor α t * (compositeValue f g y - compositeValue f g p) := by
  let z := proximalGradientStep f g t y
  let v := gradientMapping f g t y + gradient f z - gradient f y
  have hv := (gradientMapping_mem_convexSubdiff_compositeObjective hc hd hg hgc hgl ht y).2.2 p
  rw [compositeObjective_eq_coe_compositeValue hg (proximalGradientStep_mem hg hgc hgl ht y),
    compositeObjective_eq_coe_compositeValue hg hp, ← EReal.coe_add, EReal.coe_le_coe_iff,
    ← neg_sub z p, inner_neg_right] at hv
  have hu : compositeValue f g z - compositeValue f g p ≤
      ‖gradientMapping f g t y‖ * ‖z - p‖ := by
    refine le_trans (b := ⟪v, z - p⟫) ?_ ((real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (norm_gradientMapping_add_gradient_sub_le hc hd hlip ht hLt y)
        (norm_nonneg _)))
    unfold v z
    linarith only [hv]
  have hb : α * (compositeValue f g z - compositeValue f g p) ≤
      2 * ‖gradientMapping f g t y‖ ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hq hα.le, mul_le_mul_of_nonneg_left hu hα.le,
      sq_nonneg (‖gradientMapping f g t y‖ - α * ‖z - p‖ / 2)]
  rw [identifiedFactor, le_inv_mul_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb ht.le,
    gradientMapping_descent hc hd hlip hg hgc hgl ht hLt hy]

variable {x : ℕ → H} (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g))
  (hstep : ∀ k, x (k + 1) = proximalGradientStep f g t (x k))

include hp hstep

theorem proximalGradient_identified_rate_from {N : ℕ} (hN : 1 ≤ N) (hα : 0 < α)
    (hq : ∀ k ≥ N, x k ∈ effectiveDomain g →
      α * ‖x k - p‖ ^ 2 / 2 ≤ compositeValue f g (x k) - compositeValue f g p) :
    IdentifiedRateFrom (compositeValue f g) x p α t N := by
  have hmem (k : ℕ) (hk : N ≤ k) : x k ∈ effectiveDomain g := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hN.trans hk))
    rw [hstep]
    exact proximalGradientStep_mem hg hgc hgl ht _
  have hq' (k : ℕ) (hk : N ≤ k) := hq k hk (hmem k hk)
  have hρ := (identifiedFactor_mem_Ioo hα ht).1
  have hgap (n : ℕ) : compositeValue f g (x (N + n)) - compositeValue f g p ≤
      identifiedFactor α t ^ n * (compositeValue f g (x N) - compositeValue f g p) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, pow_succ', mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hρ.le)
      rw [hstep]
      apply proximalGradient_identified_step_le hc hd hlip hg hgc hgl ht hLt
        (hmem _ (Nat.le_add_right N n)) hp.1 hα
      rw [← hstep]
      exact hq' _ (by omega)
  intro n
  refine ⟨hgap n, ?_⟩
  have h0 := sub_nonneg.mpr (hp.2 (hmem N le_rfl))
  apply le_of_sq_le_sq _ (by positivity)
  rw [dist_eq_norm, mul_pow, ← pow_mul, mul_comm n, pow_mul, Real.sq_sqrt hρ.le,
    Real.sq_sqrt (by positivity), ← mul_div_assoc, le_div_iff₀ hα]
  linarith only [hgap n, hq' _ (Nat.le_add_right N n)]

theorem proximalGradient_identified_rate (hlim : Tendsto x atTop (𝓝 p))
    (hid : ∀ᶠ k in atTop, x k ∈ M) (hα : 0 < α)
    (hq : ∀ᶠ z in 𝓝[M] p, z ∈ effectiveDomain g →
      α * ‖z - p‖ ^ 2 / 2 ≤ compositeValue f g z - compositeValue f g p) :
    ∃ N ≥ 1, IdentifiedRateFrom (compositeValue f g) x p α t N := by
  have h := (tendsto_nhdsWithin_iff.mpr ⟨hlim, hid⟩).eventually hq
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and h)
  exact ⟨N, (hN N le_rfl).1, proximalGradient_identified_rate_from hc hd hlip hg hgc hgl ht hLt
    hp hstep (hN N le_rfl).1 hα fun k hk => (hN k hk).2⟩

theorem proximalGradient_identified_rate_of_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a : E} {φ : E → H} {ψ : H → E}
    (hlim : Tendsto x atTop (𝓝 p)) (hid : ∀ᶠ k in atTop, x k ∈ M)
    (hfinite : ∀ᶠ z in 𝓝[M] p, z ∈ effectiveDomain g)
    (hφ : DifferentiableAt ℝ φ a) (ha : φ a = p) (hM : ∀ᶠ z in 𝓝 a, φ z ∈ M)
    (hψ : Tendsto ψ (𝓝[M] p) (𝓝 a)) (hinv : ∀ᶠ z in 𝓝[M] p, φ (ψ z) = z)
    (hf : ContDiffAt ℝ 2 (compositeValue f g ∘ φ) a)
    (hpos : ∀ d : E, d ≠ 0 → 0 < directionalSecond (compositeValue f g ∘ φ) a d) :
    ∃ α > 0, ∃ N ≥ 1, IdentifiedRateFrom (compositeValue f g) x p α t N := by
  have hm : IsLocalMinOn (compositeValue f g) M p := hfinite.mono fun _ hz => hp.2 hz
  obtain ⟨_, c, hc', hq⟩ := hasQuadraticGrowthOn_of_chart hm hφ ha hM hψ hinv hf hpos
  refine ⟨2 * c, by positivity, proximalGradient_identified_rate hc hd hlip hg hgc hgl ht hLt
    hp hstep hlim hid (by positivity) ?_⟩
  filter_upwards [hq] with z hz _
  linarith only [hz]

end Rate

section Lasso

variable {ι K : Type*} [Fintype ι] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {r t : ℝ} {p : EuclideanSpace ℝ ι}

noncomputable def lassoSmooth (w : EuclideanSpace ℝ ι) : ℝ := ‖B w - b‖ ^ 2 / 2

private theorem lassoSmooth_eq_tikhonov : lassoSmooth B b = tikhonov B b 0 := by
  funext w
  simp [lassoSmooth, tikhonov, quadraticTracking, halfSquaredDist]

theorem convexOn_lassoSmooth : ConvexOn ℝ univ (lassoSmooth B b) := by
  rw [lassoSmooth_eq_tikhonov]
  exact strongConvexOn_zero.mp (strongConvexOn_tikhonov B b 0)

theorem compositeValue_lassoSmooth (r : ℝ) :
    compositeValue (lassoSmooth B b) (lassoPenalty r) = lassoObjective B b r := by
  funext w
  rw [compositeValue, lassoPenalty, EReal.toReal_coe]
  rfl

theorem mem_minimizers_lassoSmooth_iff (r : ℝ) (p : EuclideanSpace ℝ ι) :
    p ∈ minimizers (compositeValue (lassoSmooth B b) (lassoPenalty r))
      (effectiveDomain (lassoPenalty r)) ↔ IsMinOn (lassoObjective B b r) univ p := by
  rw [compositeValue_lassoSmooth]
  unfold lassoPenalty
  rw [effectiveDomain_coe, mem_minimizers_iff, and_iff_right (mem_univ p)]

section

variable [CompleteSpace K]

theorem hasGradientAt_lassoSmooth (w : EuclideanSpace ℝ ι) :
    HasGradientAt (lassoSmooth B b) (B.adjoint (B w - b)) w := by
  rw [lassoSmooth_eq_tikhonov, map_sub]
  simpa only [zero_smul, add_zero] using hasGradientAt_tikhonov B b 0 w

theorem differentiable_lassoSmooth : Differentiable ℝ (lassoSmooth B b) :=
  fun w => (hasGradientAt_lassoSmooth B b w).differentiableAt

theorem lipschitzWith_gradient_lassoSmooth :
    LipschitzWith (‖B‖₊ ^ 2) (gradient (lassoSmooth B b)) := by
  rw [lassoSmooth_eq_tikhonov]
  apply (lipschitzWith_gradient_tikhonov B b (show (0 : ℝ) ≤ 0 from le_rfl)).weaken
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_pow]
  exact (add_zero (‖B‖ ^ 2)).le

end

theorem lasso_active_columns_iff [DecidableEq ι] (p : EuclideanSpace ℝ ι) :
    LinearIndepOn ℝ (fun j => B (EuclideanSpace.single j 1)) {j | p j ≠ 0} ↔
      ∀ d : EuclideanSpace ℝ ι, (∀ j, p j = 0 → d j = 0) → B d = 0 → d = 0 := by
  classical
  rw [linearIndepOn_iff']
  constructor
  · intro hi d hd hB
    let s := Finset.univ.filter (fun i => p i ≠ 0)
    have hs : (s : Set ι) ⊆ {j | p j ≠ 0} := by simp [s]
    have he : ∑ i ∈ s, d i • B (EuclideanSpace.single i 1) = 0 := by
      rw [Fintype.sum_subset, ← hB]
      · simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, map_sum,
          map_smul] using congrArg B ((EuclideanSpace.basisFun ι ℝ).sum_repr d)
      · intro i h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h0 => h (by simp [hd i h0])⟩
    ext i
    by_cases hp : p i = 0
    · exact hd i hp
    exact hi s d hs he i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hp⟩)
  · intro hi s g hs he i hi'
    let d : EuclideanSpace ℝ ι := ∑ j ∈ s, g j • EuclideanSpace.single j 1
    have hd (j : ι) : d j = if j ∈ s then g j else 0 := by
      change EuclideanSpace.projₗ j d = _
      simp [d, map_sum, EuclideanSpace.projₗ, PiLp.single_apply]
    have hz : d = 0 := hi d (fun j hj => by
      rw [hd, ite_eq_right (fun h : j ∈ s => hs h hj)]) (by simpa [d] using he)
    simpa [hz, hi'] using (hd i).symm

variable [FiniteDimensional ℝ K]

theorem lasso_restricted_growth (hr : 0 < r) (hp : IsMinOn (lassoObjective B b r) univ p)
    (hrank : ∀ d : EuclideanSpace ℝ ι, (∀ j, p j = 0 → d j = 0) → B d = 0 → d = 0) :
    ∃ α > 0, ∀ w : EuclideanSpace ℝ ι, (∀ j, p j = 0 → w j = 0) →
      α * ‖w - p‖ ^ 2 / 2 ≤ lassoObjective B b r w - lassoObjective B b r p := by
  let S := ⨅ (j : ι) (_ : p j = 0), LinearMap.ker (EuclideanSpace.projₗ (𝕜 := ℝ) j)
  have hS (d : EuclideanSpace ℝ ι) : d ∈ S ↔ ∀ j, p j = 0 → d j = 0 := by
    simp only [S, Submodule.mem_iInf, LinearMap.mem_ker]
    rfl
  have hinj : Function.Injective (B.toLinearMap.domRestrict S) :=
    (injective_iff_map_eq_zero _).mpr fun d hd =>
      Subtype.ext (hrank d ((hS d).mp d.property) hd)
  obtain ⟨C, hC, hle⟩ := (B.toLinearMap.domRestrict S).injective_iff_antilipschitz.mp hinj
  have hC' : 0 < (C : ℝ) := hC
  refine ⟨((C : ℝ) ^ 2)⁻¹, by positivity, fun w hw => ?_⟩
  have hdual := lasso_dual_eq_objective B b hr hp
  have hfeas := (lasso_dual_feasible_iff B b hr _).mp (hdual ▸ EReal.coe_ne_bot _)
  rw [lasso_dual_eq B b hr, ite_eq_left hfeas, EReal.coe_eq_coe_iff] at hdual
  have hloss := quadratic_le_lassoGap B b hr w hfeas
  rw [sub_sub_sub_cancel_right, norm_sub_rev (B p), ← map_sub, lassoGap] at hloss
  have hmem := (hS (w - p)).mpr (fun j hj => by simp [hw j hj, hj])
  have hb : ‖w - p‖ ≤ (C : ℝ) * ‖B (w - p)‖ :=
    hle.le_mul_norm (map_zero _) ⟨w - p, hmem⟩
  have hs := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow, ← inv_mul_le_iff₀ (by positivity)] at hs
  linarith only [hs, hdual, hloss]

theorem lasso_identified_rate {x : ℕ → EuclideanSpace ℝ ι}
    (hr : 0 < r) (ht : 0 < t) (hLt : ‖B‖ ^ 2 * t ≤ 1)
    (hp : IsMinOn (lassoObjective B b r) univ p)
    (hrank : ∀ d : EuclideanSpace ℝ ι, (∀ j, p j = 0 → d j = 0) → B d = 0 → d = 0)
    (hstep : ∀ k, x (k + 1) =
      proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k))
    (hid : ∀ᶠ k in atTop, ∀ j, p j = 0 → x k j = 0) :
    ∃ α > 0, ∃ N ≥ 1, IdentifiedRateFrom (lassoObjective B b r) x p α t N := by
  obtain ⟨α, hα, hq⟩ := lasso_restricted_growth B b hr hp hrank
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and hid)
  refine ⟨α, hα, N, (hN N le_rfl).1, ?_⟩
  rw [← compositeValue_lassoSmooth]
  refine proximalGradient_identified_rate_from (convexOn_lassoSmooth B b)
    (differentiable_lassoSmooth B b) (lipschitzWith_gradient_lassoSmooth B b)
    (isProperFunction_lassoPenalty ι r) (convex_realEpigraph_lassoPenalty ι hr.le)
    (lowerSemicontinuous_lassoPenalty ι r) ht (by rw [NNReal.coe_pow]; exact hLt)
    ((mem_minimizers_lassoSmooth_iff B b r p).mpr hp) hstep (hN N le_rfl).1 hα ?_
  intro k hk _
  rw [compositeValue_lassoSmooth]
  exact hq _ (hN k hk).2

end Lasso

end Optimlib
