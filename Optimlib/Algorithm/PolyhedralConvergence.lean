module

public import Optimlib.Algorithm.AdaptiveRestart
public import Optimlib.Algorithm.SparseProx
public import Optimlib.Convex.PolyhedralGrowth

@[expose] public section

set_option autoImplicit false

open Filter Metric Set
open scoped NNReal Topology

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] {L : ℝ≥0} {t : ℝ}

section Composition

variable [CompleteSpace H] [CompleteSpace K] {h : K → ℝ}

theorem gradient_comp_clm (B : H →L[ℝ] K) (hd : Differentiable ℝ h) (x : H) :
    gradient (h ∘ B) x = B.adjoint (gradient h (B x)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hd (B x)).hasGradientAt.hasFDerivAt.comp x B.hasFDerivAt).congr_fderiv ?_
  ext y
  exact (B.adjoint_inner_left _ _).symm

theorem lipschitzWith_gradient_comp_clm (B : H →L[ℝ] K) (hd : Differentiable ℝ h)
    (hlip : LipschitzWith L (gradient h)) :
    LipschitzWith (L * ‖B‖₊ ^ 2) (gradient (h ∘ B)) := by
  have he : L * ‖B‖₊ ^ 2 = ‖B.adjoint‖₊ * (L * ‖B‖₊) := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mul, NNReal.coe_mul, coe_nnNorm,
      coe_nnNorm, ContinuousLinearMap.adjoint.norm_map]
    ring
  rw [he, funext (gradient_comp_clm B hd)]
  exact B.adjoint.lipschitzWith.comp (hlip.comp B.lipschitzWith)

end Composition

variable [FiniteDimensional ℝ H] {g : H → EReal} {c : ℝ} {p : H} {u : ℕ → H}

section Growth

variable {f : H → ℝ} {α : ℝ}
  (hc : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
  (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
  (hq : HasCompositeQuadraticGrowth f g p α c) (hα : 0 < α)

include hc hd hlip hg hgc hgl ht hLt hq hα

theorem HasCompositeQuadraticGrowth.proximalGradient_rate
    (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) (k : ℕ) :
    compositeValue f g (u k) - compositeValue f g p ≤
        (1 - min 1 (α * t / 2) / 2) ^ k * (compositeValue f g (u 0) - compositeValue f g p) ∧
      infDist (u k) (minimizers (compositeValue f g) (effectiveDomain g)) ≤
        Real.sqrt (2 * (compositeValue f g (u 0) - compositeValue f g p) / α) *
          Real.sqrt (1 - min 1 (α * t / 2) / 2) ^ k := by
  have hgap := hq.proximalGradient_gap_le hc hd hlip hg hgc hgl ht hLt hα hx hstep k
  refine ⟨hgap, ?_⟩
  have hk := proximalGradient_mem_compositeSublevel hd hlip hg hgc hgl ht hLt hx hstep k
  have h0 := sub_nonneg.mpr (isMinOn_iff.mp hq.1.2 _ hx.1)
  have hq0 : 0 ≤ 1 - min 1 (α * t / 2) / 2 := by linarith only [min_le_left 1 (α * t / 2)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hq0,
    div_mul_eq_mul_div, le_div_iff₀ hα]
  linarith only [(hq.2 _ hk).trans hgap]

theorem HasCompositeQuadraticGrowth.proximalGradient_dist_le
    (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) :
    ∃ y ∈ minimizers (compositeValue f g) (effectiveDomain g), Tendsto u atTop (𝓝 y) ∧
      ∀ k : ℕ, dist (u k) y ≤
        Real.sqrt (2 * t * (compositeValue f g (u 0) - compositeValue f g p)) *
          Real.sqrt (1 - min 1 (α * t / 2) / 2) ^ k / (1 - Real.sqrt (1 - min 1 (α * t / 2) / 2)) := by
  have he : t * (min 1 (α * t / 2) / (2 * t)) = min 1 (α * t / 2) / 2 := by field_simp
  have hμ : t * (min 1 (α * t / 2) / (2 * t)) ∈ Ioc (0 : ℝ) 1 := by
    rw [he]
    exact ⟨by positivity, by linarith only [min_le_left 1 (α * t / 2)]⟩
  rw [← he]
  exact (hq.proximalPLOn hc hd hg hgc hgl ht hα).proximalGradient_dist_le hc hd hlip hg hgc hgl
    ht hLt hq.1 hμ hx hstep

theorem HasCompositeQuadraticGrowth.adaptiveRestart_startBound {x : H} {m : ℕ}
    (hm : 0 < m) (hx : x ∈ compositeSublevel f g c) :
    AdaptiveRestart.HasStartBound f g t x m (t + 2 / α) :=
  AdaptiveRestart.startBound_of_luoTseng hg hgc hgl ht hm
    (hq.luoTsengErrorBound hc hd hlip hg hgc hgl ht hLt hα _) hx le_rfl

end Growth

section Polyhedral

variable [FiniteDimensional ℝ K] (B : H →L[ℝ] K) {h : K → ℝ} {μ : ℝ}
  (hμ : 0 < μ) (hs : StrongConvexOn univ μ h) (hd : Differentiable ℝ h)
  (hlip : LipschitzWith L (gradient h)) (hg : IsProperFunction g)
  (hpoly : IsPolyhedralFunction g)
  (hp : p ∈ minimizers (compositeValue (h ∘ B) g) (effectiveDomain g))
  (ht : 0 < t) (hLt : (L : ℝ) * ‖B‖ ^ 2 * t ≤ 1)

include hμ hs hd hlip hg hpoly hp ht hLt

theorem polyhedral_error_bounds (hc : compositeValue (h ∘ B) g p ≤ c) :
    ∃ α > 0, HasCompositeQuadraticGrowth (h ∘ B) g p α c ∧
      HasProximalPLOn (h ∘ B) g t (compositeValue (h ∘ B) g p) (min 1 (α * t / 2) / (2 * t))
        (compositeSublevel (h ∘ B) g c) ∧
      ∀ η : ℝ, HasLuoTsengErrorBound (h ∘ B) g t (t + 2 / α) η c := by
  obtain ⟨α, hα, hq⟩ := hpoly.exists_compositeQuadraticGrowth hg hμ hs hd hp hc
  have hf : ConvexOn ℝ univ (h ∘ B) :=
    (strongConvexOn_zero.mp (hs.mono hμ.le)).comp_linearMap B.toLinearMap
  have hd' := hd.comp B.differentiable
  exact ⟨α, hα, hq, hq.proximalPLOn hf hd' hg hpoly.convex hpoly.lowerSemicontinuous ht hα,
    hq.luoTsengErrorBound hf hd' (lipschitzWith_gradient_comp_clm B hd hlip) hg hpoly.convex
      hpoly.lowerSemicontinuous ht (by rw [NNReal.coe_mul, NNReal.coe_pow]; exact hLt) hα⟩

theorem polyhedral_proximalGradient_rate (hx : u 0 ∈ compositeSublevel (h ∘ B) g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep (h ∘ B) g t (u i)) :
    ∃ α > 0, HasCompositeQuadraticGrowth (h ∘ B) g p α c ∧ ∀ k : ℕ,
      compositeValue (h ∘ B) g (u k) - compositeValue (h ∘ B) g p ≤
        (1 - min 1 (α * t / 2) / 2) ^ k *
          (compositeValue (h ∘ B) g (u 0) - compositeValue (h ∘ B) g p) ∧
      infDist (u k) (minimizers (compositeValue (h ∘ B) g) (effectiveDomain g)) ≤
        Real.sqrt (2 * (compositeValue (h ∘ B) g (u 0) - compositeValue (h ∘ B) g p) / α) *
          Real.sqrt (1 - min 1 (α * t / 2) / 2) ^ k := by
  obtain ⟨α, hα, hq⟩ := hpoly.exists_compositeQuadraticGrowth hg hμ hs hd hp
    ((hp.2 hx.1).trans hx.2)
  have hf : ConvexOn ℝ univ (h ∘ B) :=
    (strongConvexOn_zero.mp (hs.mono hμ.le)).comp_linearMap B.toLinearMap
  exact ⟨α, hα, hq, hq.proximalGradient_rate hf (hd.comp B.differentiable)
    (lipschitzWith_gradient_comp_clm B hd hlip) hg hpoly.convex hpoly.lowerSemicontinuous ht
    (by rw [NNReal.coe_mul, NNReal.coe_pow]; exact hLt) hα hx hstep⟩

open AdaptiveRestart in
theorem polyhedral_restart_bounds {x : H} (hx : x ∈ compositeSublevel (h ∘ B) g c) :
    ∃ α > 0, HasCompositeQuadraticGrowth (h ∘ B) g p α c ∧ ∀ m : ℕ, 0 < m →
      (8 ≤ α * t * ((m : ℝ) + 1) ^ 2 → ∀ k : ℕ,
        compositeValue (h ∘ B) g (restartedFISTA (h ∘ B) g t m x k) - compositeValue (h ∘ B) g p ≤
          (1 / 2) ^ k * (compositeValue (h ∘ B) g x - compositeValue (h ∘ B) g p)) ∧
      HasStartBound (h ∘ B) g t x m (t + 2 / α) ∧
      ∀ N : ℕ, let R := rejectionLimit t (t + 2 / α) m
        ∃ n ≤ N + R, let s := run (h ∘ B) g t x m n
          (s.accepted = N ∨ s.residual = 0) ∧
          s.residual ≤ ‖gradientMapping (h ∘ B) g t x‖ / 2 ^ N ∧
          s.rejected ≤ R ∧ s.iterations + m ≤ (N + 1) * (m * 2 ^ R) ∧
          s.evaluations ≤ 1 + N + R ∧ s.work + m ≤ (N + 1) * (m * 2 ^ R) + 1 + N + R := by
  obtain ⟨α, hα, hq⟩ := hpoly.exists_compositeQuadraticGrowth hg hμ hs hd hp
    ((hp.2 hx.1).trans hx.2)
  have hc : ConvexOn ℝ univ (h ∘ B) :=
    (strongConvexOn_zero.mp (hs.mono hμ.le)).comp_linearMap B.toLinearMap
  have hd' := hd.comp B.differentiable
  have hl := lipschitzWith_gradient_comp_clm B hd hlip
  have hstep : ((L * ‖B‖₊ ^ 2 : ℝ≥0) : ℝ) * t ≤ 1 := by
    simpa only [NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm] using hLt
  refine ⟨α, hα, hq, fun m hm => ?_⟩
  have hb := hq.adaptiveRestart_startBound hc hd' hl hg hpoly.convex hpoly.lowerSemicontinuous
    ht hstep hα hm hx
  exact ⟨fun hlen => hq.restartedFISTA_half hc hd' hl hg hpoly.convex hpoly.lowerSemicontinuous
    ht hstep hα hm hlen hx, hb, complexity hc hd' hl hg hpoly.convex hpoly.lowerSemicontinuous
      ht hstep hb hm hx.1⟩

end Polyhedral

section ElasticNet

variable {ι : Type*} [Fintype ι] [FiniteDimensional ℝ K] {r γ : ℝ}

theorem elasticNet_proximalGradient_rate (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K)
    (hr : 0 < r) (hγ : 0 < γ) (ht : 0 < t) (hLt : ‖B‖ ^ 2 * t ≤ 1)
    {w : ℕ → EuclideanSpace ℝ ι}
    (hstep : ∀ i, w (i + 1) = proximalGradientStep (lassoSmooth B b) (elasticNetPenalty r γ) t (w i)) :
    let F := compositeValue (lassoSmooth B b) (elasticNetPenalty r γ)
    ∃ p ∈ minimizers F (effectiveDomain (elasticNetPenalty r γ)), ∀ k : ℕ,
      F (w k) - F p ≤ (1 - min 1 (γ * t / 2) / 2) ^ k * (F (w 0) - F p) ∧
      dist (w k) p ≤ Real.sqrt (2 * (F (w 0) - F p) / γ) *
        Real.sqrt (1 - min 1 (γ * t / 2) / 2) ^ k := by
  intro F
  obtain ⟨p, hp, hu⟩ := existsUnique_elasticNet_minimizer B b hr hγ
  have hq := hasCompositeQuadraticGrowth_elasticNet B b hr hγ hp (F (w 0))
  have hx : w 0 ∈ compositeSublevel (lassoSmooth B b) (elasticNetPenalty r γ) (F (w 0)) :=
    ⟨EReal.coe_ne_top _, le_rfl⟩
  refine ⟨p, hp, fun k => ?_⟩
  have h := hq.proximalGradient_rate (convexOn_lassoSmooth B b) (differentiable_lassoSmooth B b)
    (lipschitzWith_gradient_lassoSmooth B b) (isProperFunction_elasticNetPenalty ι r γ)
    (convex_realEpigraph_elasticNetPenalty ι hr.le hγ.le)
    (lowerSemicontinuous_elasticNetPenalty ι r γ) ht (by rw [NNReal.coe_pow]; exact hLt)
    hγ hx hstep k
  rw [eq_singleton_iff_unique_mem.mpr ⟨hp, hu⟩, infDist_singleton] at h
  exact h

end ElasticNet

end Optimlib
