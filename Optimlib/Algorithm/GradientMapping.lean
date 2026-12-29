module

public import Optimlib.Algorithm.ProximalGradient
public import Optimlib.Variational.EpiMinimizers
public import Optimlib.Variational.NaturalResidual
import Mathlib.Tactic.Module
import Optimlib.Algorithm.DouglasRachford
import Optimlib.Convex.ConvexOperations
import Optimlib.Convex.Differentiability
import Optimlib.Convex.Smoothness
import Optimlib.Convex.SubdiffSum

@[expose] public section

set_option autoImplicit false

open Filter
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} {f : H → ℝ} {g : H → EReal} {x : H}

noncomputable def compositeObjective (f : H → ℝ) (g : H → EReal) (x : H) : EReal :=
  ↑(f x) + g x

@[simp] theorem effectiveDomain_compositeObjective (f : H → ℝ) (g : H → EReal) :
    effectiveDomain (compositeObjective f g) = effectiveDomain g := by
  ext y
  rw [mem_effectiveDomain, mem_effectiveDomain, compositeObjective]
  exact ⟨fun h he => h (by rw [he, EReal.coe_add_top]), EReal.add_ne_top (EReal.coe_ne_top _)⟩

theorem isProperFunction_compositeObjective (hg : IsProperFunction g) :
    IsProperFunction (compositeObjective f g) := by
  refine ⟨fun y => EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, hg.ne_bot y⟩, ?_⟩
  rw [effectiveDomain_compositeObjective]
  exact hg.nonempty

theorem compositeObjective_eq_coe_compositeValue (hg : IsProperFunction g)
    (hx : x ∈ effectiveDomain g) : compositeObjective f g x = ↑(compositeValue f g x) := by
  rw [compositeObjective, compositeValue, EReal.coe_add, hg.coe_toReal hx]

theorem toReal_compositeObjective (hg : IsProperFunction g) (hx : x ∈ effectiveDomain g) :
    (compositeObjective f g x).toReal = compositeValue f g x := by
  rw [compositeObjective_eq_coe_compositeValue hg hx, EReal.toReal_coe]

theorem isMinOn_compositeObjective_iff (hg : IsProperFunction g) :
    IsMinOn (compositeObjective f g) Set.univ x ↔
      x ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
  rw [isMinOn_univ_iff, mem_minimizers_iff, isMinOn_iff]
  have hle {y : H} (hx : x ∈ effectiveDomain g) (hy : y ∈ effectiveDomain g) :
      compositeObjective f g x ≤ compositeObjective f g y ↔
        compositeValue f g x ≤ compositeValue f g y := by
    rw [compositeObjective_eq_coe_compositeValue hg hx,
      compositeObjective_eq_coe_compositeValue hg hy, EReal.coe_le_coe_iff]
  constructor
  · intro h
    obtain ⟨y, hy⟩ := (isProperFunction_compositeObjective (f := f) hg).nonempty
    have hx : x ∈ effectiveDomain (compositeObjective f g) := ne_top_of_le_ne_top hy (h y)
    rw [effectiveDomain_compositeObjective] at hx
    exact ⟨hx, fun z hz => (hle hx hz).mp (h z)⟩
  · rintro ⟨hx, h⟩ y
    by_cases hy : g y = ⊤
    · rw [compositeObjective, compositeObjective, hy, EReal.coe_add_top]
      exact le_top
    exact (hle hx hy).mpr (h y hy)

theorem argmin_compositeObjective (hg : IsProperFunction g) :
    argmin (compositeObjective f g) = minimizers (compositeValue f g) (effectiveDomain g) := by
  ext y
  rw [(isProperFunction_compositeObjective hg).mem_argmin_iff,
    ← isMinOn_compositeObjective_iff hg, isMinOn_univ_iff, le_iInf_iff]

theorem lowerSemicontinuous_compositeObjective [TopologicalSpace H] (hf : Continuous f)
    (hgl : LowerSemicontinuous g) : LowerSemicontinuous (compositeObjective f g) := by
  rw [lowerSemicontinuous_iff_isClosed_realEpigraph] at hgl ⊢
  have he : realEpigraph (compositeObjective f g) =
      (fun p : H × ℝ => (p.1, p.2 - f p.1)) ⁻¹' realEpigraph g := by
    ext p
    rw [Set.mem_preimage, mem_realEpigraph, mem_realEpigraph, compositeObjective, add_comm]
    simp only [EReal.coe_sub, EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _))]
  rw [he]
  exact hgl.preimage (by fun_prop)

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem convex_realEpigraph_compositeObjective (hc : ConvexOn ℝ Set.univ f)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) :
    Convex ℝ (realEpigraph (compositeObjective f g)) :=
  convex_realEpigraph_add (fun _ => EReal.coe_ne_bot _) hg.ne_bot
    (convex_realEpigraph_coe_iff.mpr hc) hgc

variable [FiniteDimensional ℝ H] {t : ℝ} {L : ℝ≥0}

theorem mem_convexSubdiff_compositeObjective_iff (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    {u : H} : u ∈ convexSubdiff (compositeObjective f g) x ↔
      u - gradient f x ∈ convexSubdiff g x := by
  by_cases hx : x ∈ effectiveDomain g
  · change u ∈ convexSubdiff ((fun y => (f y : EReal)) + g) x ↔ _
    rw [add_comm, convexSubdiff_add hg (isProperFunction_coe f) hgc
      (convex_realEpigraph_coe_iff.mpr hc) hx (EReal.coe_ne_top _)
      ⟨x, hx, EReal.coe_ne_top _, (continuous_coe_real_ereal.comp hd.continuous).continuousAt⟩,
      (hasGradientAt_iff_convexSubdiff_coe_eq_singleton hc).mp (hd x).hasGradientAt, Set.mem_add]
    constructor
    · rintro ⟨v, hv, w, hw, rfl⟩
      rwa [Set.mem_singleton_iff.mp hw, add_sub_cancel_right]
    exact fun h => ⟨_, h, _, rfl, sub_add_cancel _ _⟩
  · have hy : x ∉ effectiveDomain (compositeObjective f g) := by
      rwa [effectiveDomain_compositeObjective]
    exact iff_of_false (fun h => hy h.1) (fun h => hx h.1)

noncomputable def proximalGradientStep (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) : H :=
  prox g t (x - t • gradient f x)

noncomputable def gradientMapping (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) : H :=
  t⁻¹ • (x - proximalGradientStep f g t x)

theorem proximalGradientStep_mem (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (x : H) :
    proximalGradientStep f g t x ∈ effectiveDomain g :=
  (prox_mem_convexSubdiff hg hgc hgl ht _).1

theorem sub_proximalGradientStep_eq_smul_gradientMapping (ht : 0 < t) (x : H) :
    x - proximalGradientStep f g t x = t • gradientMapping f g t x := by
  rw [gradientMapping, smul_inv_smul₀ ht.ne']

theorem gradientMapping_sub_gradient_mem_convexSubdiff (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g) (ht : 0 < t) (x : H) :
    gradientMapping f g t x - gradient f x ∈ convexSubdiff g (proximalGradientStep f g t x) := by
  have h := prox_mem_convexSubdiff hg hgc hgl ht (x - t • gradient f x)
  rw [sub_right_comm, smul_sub, inv_smul_smul₀ ht.ne'] at h
  exact h

theorem gradientMapping_mem_convexSubdiff_compositeObjective (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (hgl : LowerSemicontinuous g) (ht : 0 < t) (x : H) :
    gradientMapping f g t x + gradient f (proximalGradientStep f g t x) - gradient f x ∈
      convexSubdiff (compositeObjective f g) (proximalGradientStep f g t x) := by
  rw [mem_convexSubdiff_compositeObjective_iff hc hd hg hgc, sub_right_comm,
    add_sub_cancel_right]
  exact gradientMapping_sub_gradient_mem_convexSubdiff hg hgc hgl ht x

theorem gradientMapping_eq_zero_iff_fixedPoint (ht : 0 < t) (x : H) :
    gradientMapping f g t x = 0 ↔ proximalGradientStep f g t x = x := by
  rw [gradientMapping, smul_eq_zero, or_iff_right (inv_ne_zero ht.ne'), sub_eq_zero, eq_comm]

theorem proximalGradientStep_eq_self_iff (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (x : H) : proximalGradientStep f g t x = x ↔
      x ∈ minimizers (compositeValue f g) (effectiveDomain g) := by
  rw [proximalGradientStep, prox_eq_iff hg hgc hgl ht, sub_right_comm, sub_self, smul_sub,
    smul_zero, inv_smul_smul₀ ht.ne', ← isMinOn_compositeObjective_iff hg,
    ← zero_mem_convexSubdiff_iff (isProperFunction_compositeObjective hg),
    mem_convexSubdiff_compositeObjective_iff hc hd hg hgc]

theorem gradientMapping_eq_zero_iff (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (x : H) : gradientMapping f g t x = 0 ↔
      x ∈ minimizers (compositeValue f g) (effectiveDomain g) :=
  (gradientMapping_eq_zero_iff_fixedPoint ht x).trans
    (proximalGradientStep_eq_self_iff hc hd hg hgc hgl ht x)

theorem gradientMapping_descent (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hx : x ∈ effectiveDomain g) :
    t * ‖gradientMapping f g t x‖ ^ 2 / 2 ≤
      compositeValue f g x - compositeValue f g (proximalGradientStep f g t x) := by
  have h := proximalGradient_step_le hc hd hlip hg hgc hgl ht hLt hx
    (a := x) (b := proximalGradientStep f g t x) rfl
  rw [sub_self, norm_zero, zero_pow (by decide), norm_sub_rev,
    sub_proximalGradientStep_eq_smul_gradientMapping ht, norm_smul, Real.norm_of_nonneg ht.le,
    le_div_iff₀ (by positivity)] at h
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

theorem gradientMapping_descent_compositeObjective (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (x : H) :
    (↑(t * ‖gradientMapping f g t x‖ ^ 2 / 2 : ℝ) : EReal) ≤
      compositeObjective f g x - compositeObjective f g (proximalGradientStep f g t x) := by
  rw [compositeObjective_eq_coe_compositeValue hg (proximalGradientStep_mem hg hgc hgl ht x)]
  by_cases hx : g x = ⊤
  · rw [compositeObjective, hx, EReal.coe_add_top, EReal.top_sub_coe]
    exact le_top
  rw [compositeObjective_eq_coe_compositeValue hg hx, ← EReal.coe_sub]
  exact EReal.coe_le_coe (gradientMapping_descent hc hd hlip hg hgc hgl ht hLt hx)

theorem gradientMapping_zero (ht : 0 < t) (x : H) :
    gradientMapping f (fun _ => 0) t x = gradient f x := by
  rw [gradientMapping, proximalGradientStep, prox_zero ht, sub_sub_cancel, inv_smul_smul₀ ht.ne']

theorem gradientMapping_convexIndicator {C : Set H} (hne : C.Nonempty) (hcl : IsClosed C)
    (hc : Convex ℝ C) (ht : 0 < t) (x : H) :
    gradientMapping f (convexIndicator C) t x =
      t⁻¹ • naturalResidual hne hcl hc (gradient f) t x := by
  have he (z : H) : prox (convexIndicator C) t z = metricProjection hne hcl hc z := by
    rw [prox_convexIndicator_eq_iff hne hcl hc ht, mem_minimizers_halfSquaredDist_iff hc,
      ← metricProjection_eq_iff hne hcl hc]
  rw [gradientMapping, proximalGradientStep, he, naturalResidual, viStep]

omit [FiniteDimensional ℝ H] in
private theorem isAveraged_comp_firmlyNonexpansive {J K : H → H}
    (hJ : IsFirmlyNonexpansive J) (hK : IsFirmlyNonexpansive K) :
    IsAveraged (2 / 3) (K ∘ J) := by
  refine ⟨by norm_num, by norm_num, fun x => (3 / 2 : ℝ) • K (J x) - (1 / 2 : ℝ) • x,
    ?_, fun x => by rw [Function.comp_apply]; module⟩
  refine lipschitzWith_iff_norm_sub_le.mpr fun x y => ?_
  rw [NNReal.coe_one, one_mul, sub_sub_sub_comm, ← smul_sub, ← smul_sub,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real (_ • _) (_ • _),
    real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul]
  have h := sq_nonneg ‖J x - J y - (1 / 2 : ℝ) • (x - y + (K (J x) - K (J y)))‖
  rw [norm_sub_sq_real, norm_smul, mul_pow, norm_add_sq_real,
    real_inner_smul_right, inner_add_right,
    real_inner_comm (K (J x) - K (J y)) (x - y),
    real_inner_comm (K (J x) - K (J y)) (J x - J y)] at h
  norm_num [Real.norm_eq_abs] at h ⊢
  linarith only [h, hJ x y, hK (J x) (J y)]

private theorem firmlyNonexpansive_gradientStep (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) :
    IsFirmlyNonexpansive (fun x => x - t • gradient f x) := by
  have hL : L ≤ (t⁻¹).toNNReal := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity), ← one_div, le_div_iff₀ ht]
    exact hLt
  have h : IsFirmlyNonexpansive (fun x => t • gradient f x) := by
    intro x y
    have hxy := gradient_cocoercive_of_convexOn hc hd (Real.toNNReal_pos.mpr (inv_pos.mpr ht))
      (hlip.weaken hL) x y
    rw [Real.coe_toNNReal _ (by positivity), le_inv_mul_iff₀ ht] at hxy
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le, real_inner_smul_left, mul_pow,
      sq t, mul_assoc]
    exact mul_le_mul_of_nonneg_left hxy ht.le
  exact h.id_sub

theorem isAveraged_proximalGradientStep (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) :
    IsAveraged (2 / 3) (proximalGradientStep f g t) :=
  isAveraged_comp_firmlyNonexpansive (firmlyNonexpansive_gradientStep hc hd hlip ht hLt)
    (isFirmlyNonexpansive_prox hg hgc hgl ht)

theorem norm_gradientMapping_add_gradient_sub_le (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (x : H) :
    ‖gradientMapping f g t x + gradient f (proximalGradientStep f g t x) - gradient f x‖ ≤
      ‖gradientMapping f g t x‖ := by
  have h := (firmlyNonexpansive_gradientStep hc hd hlip ht hLt).lipschitz.norm_sub_le
    x (proximalGradientStep f g t x)
  rw [NNReal.coe_one, one_mul, sub_sub_sub_comm,
    sub_proximalGradientStep_eq_smul_gradientMapping ht, ← smul_sub, ← smul_sub,
    norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    mul_le_mul_iff_right₀ ht, sub_sub_eq_add_sub] at h
  exact h

variable {x : ℕ → H}

private theorem proximalGradient_eq_iterate
    (hstep : ∀ i, x (i + 1) = proximalGradientStep f g t (x i)) :
    x = fun i => (proximalGradientStep f g t)^[i] (x 0) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [hstep, ih, Function.iterate_succ_apply']

theorem proximalGradient_summable_increment_sq (hc : ConvexOn ℝ Set.univ f)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    (hstep : ∀ i, x (i + 1) = proximalGradientStep f g t (x i)) :
    Summable (fun i : ℕ => ‖x (i + 1) - x i‖ ^ 2) := by
  obtain ⟨p, hp⟩ := hp
  rw [proximalGradient_eq_iterate hstep]
  exact (isAveraged_proximalGradientStep hc hd hlip hg hgc hgl ht hLt).summable_increment_sq
    ((proximalGradientStep_eq_self_iff hc hd hg hgc hgl ht p).mpr hp) (x 0)

theorem proximalGradient_tendsto (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    (hstep : ∀ i, x (i + 1) = proximalGradientStep f g t (x i)) :
    ∃ p ∈ minimizers (compositeValue f g) (effectiveDomain g), Tendsto x atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := hp
  have he := proximalGradientStep_eq_self_iff hc hd hg hgc hgl ht
  have hav := isAveraged_proximalGradientStep hc hd hlip hg hgc hgl ht hLt
  obtain ⟨q, hq, h⟩ := hav.exists_tendsto_iterate ((he p).mpr hp) (x 0)
  rw [proximalGradient_eq_iterate hstep]
  exact ⟨q, (he q).mp hq, h⟩

end Optimlib
