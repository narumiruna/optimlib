module

public import Optimlib.Algorithm.GradientMapping
public import Optimlib.Convex.ErrorBound

@[expose] public section

set_option autoImplicit false

open Set
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*}

def compositeSublevel (f : H → ℝ) (g : H → EReal) (c : ℝ) : Set H :=
  {x | x ∈ effectiveDomain g ∧ compositeValue f g x ≤ c}

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

noncomputable def proximalModel (f : H → ℝ) (g : H → EReal) (t : ℝ) (x z : H) : ℝ :=
  f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * t) + (g z).toReal

noncomputable def proximalModelDecrease (f : H → ℝ) (g : H → EReal) (t : ℝ) (x : H) : ℝ :=
  2 * (compositeValue f g x - proximalModel f g t x (proximalGradientStep f g t x)) / t

def HasProximalPLOn (f : H → ℝ) (g : H → EReal) (t m μ : ℝ) (s : Set H) : Prop :=
  ∀ x ∈ s, x ∈ effectiveDomain g → 2 * μ * (compositeValue f g x - m) ≤
    proximalModelDecrease f g t x

variable {f : H → ℝ} {g : H → EReal} {t m μ c : ℝ} {x z : H} {L : ℝ≥0} {s : Set H}

theorem exists_nearest_composite_minimizer (hf : Continuous f) (hg : IsProperFunction g)
    (hgl : LowerSemicontinuous g)
    (hne : (minimizers (compositeValue f g) (effectiveDomain g)).Nonempty)
    (x : H) : ∃ y ∈ minimizers (compositeValue f g) (effectiveDomain g),
      Metric.infDist x (minimizers (compositeValue f g) (effectiveDomain g)) = dist x y := by
  have hcl : IsClosed (minimizers (compositeValue f g) (effectiveDomain g)) := by
    obtain ⟨p, hp⟩ := hne
    have hmin := (isMinOn_compositeObjective_iff hg).mpr hp
    have he : minimizers (compositeValue f g) (effectiveDomain g) =
        compositeObjective f g ⁻¹' Iic (compositeObjective f g p) := by
      ext y
      rw [← isMinOn_compositeObjective_iff hg, isMinOn_univ_iff, mem_preimage, mem_Iic]
      exact ⟨fun h => h p, fun h z => h.trans (hmin (mem_univ z))⟩
    rw [he]
    exact (lowerSemicontinuous_compositeObjective hf hgl).isClosed_preimage _
  exact hcl.exists_infDist_eq_dist hne x

theorem compositeValue_le_proximalModel (hd : Differentiable ℝ f)
    (hlip : LipschitzWith L (gradient f)) (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (x : H) (_hz : z ∈ effectiveDomain g) :
    compositeValue f g z ≤ proximalModel f g t x z := by
  refine add_le_add_left ((descent_lemma (x := x) (y := z) (fun y _ => hd y)
    hlip.lipschitzOnWith).trans (add_le_add_right ?_ _)) _
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right hLt (sq_nonneg ‖z - x‖)]

theorem HasProximalPLOn.step_le (hpl : HasProximalPLOn f g t m μ s) (ht : 0 < t)
    (hs : x ∈ s) (hx : x ∈ effectiveDomain g) :
    proximalModel f g t x (proximalGradientStep f g t x) - m ≤
      (1 - t * μ) * (compositeValue f g x - m) := by
  have h := (le_div_iff₀ ht).mp (hpl x hs hx)
  linarith only [h]

theorem proximalModel_proximalGradientStep_le (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g) (ht : 0 < t)
    (x : H) (hz : z ∈ effectiveDomain g) :
    proximalModel f g t x (proximalGradientStep f g t x) +
      ‖z - proximalGradientStep f g t x‖ ^ 2 / (2 * t) ≤ proximalModel f g t x z := by
  let b := proximalGradientStep f g t x
  have hs := gradientMapping_sub_gradient_mem_convexSubdiff (f := f) hg hgc hgl ht x
  have h := hs.2.2 z
  rw [← hg.coe_toReal hs.1, ← hg.coe_toReal hz, ← EReal.coe_add, EReal.coe_le_coe_iff,
    inner_sub_left, gradientMapping, real_inner_smul_left, ← neg_sub b x, inner_neg_left,
    real_inner_comm _ (b - x)] at h
  unfold proximalModel
  rw [← sub_add_sub_cancel z b x, norm_add_sq_real, inner_add_right]
  field_simp at h ⊢
  linarith only [h]

theorem norm_gradientMapping_sq_le_proximalModelDecrease (hg : IsProperFunction g)
    (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g) (ht : 0 < t)
    (hx : x ∈ effectiveDomain g) :
    ‖gradientMapping f g t x‖ ^ 2 ≤ proximalModelDecrease f g t x := by
  have h := proximalModel_proximalGradientStep_le (f := f) hg hgc hgl ht x hx
  rw [sub_proximalGradientStep_eq_smul_gradientMapping ht, norm_smul,
    Real.norm_of_nonneg ht.le, show proximalModel f g t x x = compositeValue f g x by
      simp [proximalModel, compositeValue]] at h
  unfold proximalModelDecrease
  field_simp at h ⊢
  linarith only [h]

theorem proximalModelDecrease_zero (ht : 0 < t) (x : H) :
    proximalModelDecrease f (fun _ => 0) t x = ‖gradient f x‖ ^ 2 := by
  rw [proximalModelDecrease, proximalModel, proximalGradientStep, prox_zero ht,
    sub_right_comm, sub_self, zero_sub, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg ht.le, compositeValue]
  field_simp
  ring

theorem hasProximalPLOn_zero_iff (ht : 0 < t) :
    HasProximalPLOn f (fun _ => 0) t m μ univ ↔ HasPL f m μ := by
  simp [HasProximalPLOn, HasPL, proximalModelDecrease_zero ht, effectiveDomain, compositeValue]

section Descent

variable {u : ℕ → H} (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
  (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
  (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)

include hd hlip hg hgc hgl ht hLt

theorem proximalGradientStep_mem_compositeSublevel (hx : x ∈ compositeSublevel f g c) :
    proximalGradientStep f g t x ∈ compositeSublevel f g c := by
  have hb := proximalGradientStep_mem (f := f) hg hgc hgl ht x
  refine ⟨hb, (compositeValue_le_proximalModel hd hlip ht hLt x hb).trans ?_⟩
  have h := (sq_nonneg _).trans
    (norm_gradientMapping_sq_le_proximalModelDecrease (f := f) hg hgc hgl ht hx.1)
  rw [proximalModelDecrease, le_div_iff₀ ht] at h
  linarith only [h, hx.2]

theorem proximalGradient_mem_compositeSublevel (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) (k : ℕ) :
    u k ∈ compositeSublevel f g c := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [hstep]
    exact proximalGradientStep_mem_compositeSublevel hd hlip hg hgc hgl ht hLt ih

theorem HasProximalPLOn.proximalGradient_gap_le
    (hpl : HasProximalPLOn f g t m μ (compositeSublevel f g c))
    (hμ : t * μ ∈ Ioc (0 : ℝ) 1) (hx : u 0 ∈ compositeSublevel f g c)
    (hstep : ∀ i, u (i + 1) = proximalGradientStep f g t (u i)) (k : ℕ) :
    compositeValue f g (u k) - m ≤ (1 - t * μ) ^ k * (compositeValue f g (u 0) - m) := by
  refine le_geom (u := fun i => compositeValue f g (u i) - m) (sub_nonneg.mpr hμ.2) k ?_
  intro i _
  rw [hstep]
  have hi := proximalGradient_mem_compositeSublevel hd hlip hg hgc hgl ht hLt hx hstep i
  exact (sub_le_sub_right (compositeValue_le_proximalModel hd hlip ht hLt (u i)
    (proximalGradientStep_mem (f := f) hg hgc hgl ht (u i))) _).trans (hpl.step_le ht hi hi.1)

end Descent

end Optimlib
