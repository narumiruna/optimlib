module

public import Optimlib.Algorithm.InexactProximal
public import Optimlib.Algorithm.ProximalPL

@[expose] public section

set_option autoImplicit false

open Finset
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {f : H → ℝ} {g : H → EReal} {L : ℝ≥0} {t ε m μ : ℝ} {a b p : H}
  {s : Set H} {x : ℕ → H} {e : ℕ → ℝ} {N : ℕ}

theorem IsInexactProxStep.model_le
    (h : IsInexactProxStep g t (a - t • gradient f a) b ε)
    (hg : IsProperFunction g) (ht : 0 < t) (hp : p ∈ effectiveDomain g) :
    proximalModel f g t a b + ‖b - p‖ ^ 2 / (2 * t) ≤ proximalModel f g t a p + ε := by
  have hh := h.gap_le hg ht hp
  rw [sub_right_comm a _ p, sub_right_comm a _ b, norm_sub_sq_real (a - p), norm_sub_sq_real (a - b),
    real_inner_smul_right, real_inner_smul_right, real_inner_comm _ (a - p),
    real_inner_comm _ (a - b), ← neg_sub p a, ← neg_sub b a, norm_neg, norm_neg,
    inner_neg_right, inner_neg_right] at hh
  unfold proximalModel
  field_simp at hh ⊢
  linarith only [hh]

theorem IsInexactProxStep.proximalGradient_le
    (h : IsInexactProxStep g t (a - t • gradient f a) b ε)
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hg : IsProperFunction g) (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hp : p ∈ effectiveDomain g) :
    compositeValue f g b - compositeValue f g p ≤
      (‖a - p‖ ^ 2 - ‖b - p‖ ^ 2) / (2 * t) + ε := by
  have hm := h.model_le hg ht hp
  have hv := compositeValue_le_proximalModel hd hlip ht hLt a h.1
  have hl := add_inner_gradient_le_of_convexOn hc (Set.mem_univ a) (Set.mem_univ p) (hd a)
  unfold proximalModel at hm hv
  rw [norm_sub_rev a p, sub_div]
  unfold compositeValue at hv ⊢
  linarith only [hm, hv, hl]

theorem inexactProximalGradient_average_le
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g))
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hp : p ∈ effectiveDomain g) (hN : 0 < N)
    (hs : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) (e i)) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ compositeValue f g z - compositeValue f g p ≤
      (‖x 0 - p‖ ^ 2 / (2 * t) + ∑ i ∈ range N, e i) / N := by
  intro z
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hF := convexOn_compositeValue hc hg hgc
  have hmem (i : ℕ) (hi : i ∈ range N) : x (i + 1) ∈ effectiveDomain g :=
    (hs i (mem_range.mp hi)).1
  have hw : ∑ _i ∈ range N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn.ne']
  have hz : z ∈ effectiveDomain g := by
    simpa only [z, iterateAverage, ← Finset.smul_sum] using
      hF.1.sum_mem (z := fun i => x (i + 1)) (fun _ _ => inv_nonneg.mpr hn.le) hw hmem
  have hj : N * compositeValue f g z ≤ ∑ i ∈ range N, compositeValue f g (x (i + 1)) := by
    rw [← le_inv_mul_iff₀ hn]
    simpa only [z, iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      hF.map_sum_le (p := fun i => x (i + 1)) (fun _ _ => inv_nonneg.mpr hn.le) hw hmem
  have hsum := sum_range_le_of_telescope (k := N) (v := fun i => ‖x i - p‖ ^ 2 / (2 * t))
    (e := fun i => compositeValue f g (x (i + 1)) - compositeValue f g p - e i) (fun i hi => by
      rw [← sub_div]
      exact sub_le_iff_le_add.mpr ((hs i hi).proximalGradient_le hc hd hlip hg ht hLt hp))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  refine ⟨hz, (le_div_iff₀ hn).mpr ?_⟩
  linarith only [hj, hsum, show 0 ≤ ‖x N - p‖ ^ 2 / (2 * t) by positivity]

theorem inexactProximalGradient_average_le_infDist
    (hc : ConvexOn ℝ Set.univ f) (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1)
    (hp : p ∈ minimizers (compositeValue f g) (effectiveDomain g)) (hN : 0 < N)
    (hs : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) (e i)) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ compositeValue f g z - compositeValue f g p ≤
      (Metric.infDist (x 0) (minimizers (compositeValue f g) (effectiveDomain g)) ^ 2 /
        (2 * t) + ∑ i ∈ range N, e i) / N := by
  obtain ⟨y, hy, he⟩ := exists_nearest_composite_minimizer hd.continuous hg hgl ⟨_, hp⟩ (x 0)
  have heq : compositeValue f g p = compositeValue f g y :=
    le_antisymm (hp.2 hy.1) (hy.2 hp.1)
  rw [he, dist_eq_norm, heq]
  exact inexactProximalGradient_average_le hc hd hlip hg hgc ht hLt hy.1 hN hs

theorem HasProximalPLOn.inexact_step_le (hpl : HasProximalPLOn f g t m μ s)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hs : a ∈ s) (ha : a ∈ effectiveDomain g)
    (h : IsInexactProxStep g t (a - t • gradient f a) b ε) :
    compositeValue f g b - m ≤ (1 - t * μ) * (compositeValue f g a - m) + ε := by
  have hm := h.model_le hg ht (proximalGradientStep_mem (f := f) hg hgc hgl ht a)
  have hv := compositeValue_le_proximalModel hd hlip ht hLt a h.1
  have hn : 0 ≤ ‖b - proximalGradientStep f g t a‖ ^ 2 / (2 * t) := by positivity
  linarith only [hm, hv, hn, hpl.step_le ht hs ha]

theorem HasProximalPLOn.inexact_gap_le (hpl : HasProximalPLOn f g t m μ s)
    (hd : Differentiable ℝ f) (hlip : LipschitzWith L (gradient f))
    (hg : IsProperFunction g) (hgc : Convex ℝ (realEpigraph g)) (hgl : LowerSemicontinuous g)
    (ht : 0 < t) (hLt : (L : ℝ) * t ≤ 1) (hμ : t * μ ≤ 1) (hx : x 0 ∈ effectiveDomain g)
    (hs : ∀ i < N, x i ∈ s)
    (h : ∀ i < N, IsInexactProxStep g t (x i - t • gradient f (x i)) (x (i + 1)) (e i)) :
    let q := 1 - t * μ
    compositeValue f g (x N) - m ≤ q ^ N * (compositeValue f g (x 0) - m) +
      ∑ i ∈ range N, e i * q ^ (N - 1 - i) := by
  intro q
  induction N with
  | zero => simp
  | succ n ih =>
    have hmem : x n ∈ effectiveDomain g := by
      cases n with
      | zero => exact hx
      | succ j => exact (h j (by omega)).1
    have hq : 0 ≤ q := sub_nonneg.mpr hμ
    have hi := ih (fun i hi => hs i (by omega)) (fun i hi => h i (by omega))
    apply (hpl.inexact_step_le hd hlip hg hgc hgl ht hLt (hs n (by omega)) hmem
      (h n (by omega))).trans
    apply (add_le_add_left (mul_le_mul_of_nonneg_left hi hq) (e n)).trans
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, mul_add,
      mul_sum, pow_succ', mul_assoc, add_assoc]
    apply le_of_eq
    congr 2
    apply sum_congr rfl
    intro i hi
    rw [show n - i = n - 1 - i + 1 by have := mem_range.mp hi; omega, pow_succ']
    ring

end Optimlib
