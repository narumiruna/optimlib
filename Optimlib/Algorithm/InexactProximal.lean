module

public import Optimlib.Algorithm.Proximal
public import Optimlib.Algorithm.Subgradient
public import Optimlib.Convex.EpsilonSubdiff
import Optimlib.Convex.SubdiffApproximation

@[expose] public section

set_option autoImplicit false

open Finset

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {g : H → EReal} {a b p : H} {t ε : ℝ}

def IsInexactProxStep (g : H → EReal) (t : ℝ) (a b : H) (ε : ℝ) : Prop :=
  t⁻¹ • (a - b) ∈ epsilonSubdiff g b ε

open scoped RealInnerProductSpace in
theorem IsInexactProxStep.eq_of_zero_function
    (h : IsInexactProxStep (fun _ => (0 : EReal)) t a b ε) (ht : 0 < t) : b = a := by
  by_contra hne
  let u := t⁻¹ • (a - b)
  have hu : u ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') (sub_ne_zero.mpr (Ne.symm hne))
  have hy := h.2.2 (((ε + 1) / ⟪u, u⟫) • u + b)
  rw [zero_add, zero_add, EReal.coe_le_coe_iff, add_sub_cancel_right, real_inner_smul_right,
    div_mul_cancel₀ _ (real_inner_self_pos.mpr hu).ne'] at hy
  exact (lt_add_one ε).not_ge hy

theorem IsInexactProxStep.gap_le (h : IsInexactProxStep g t a b ε)
    (hg : IsProperFunction g) (ht : 0 < t) (hp : p ∈ effectiveDomain g) :
    (g b).toReal - (g p).toReal ≤
      (‖a - p‖ ^ 2 - ‖b - p‖ ^ 2 - ‖a - b‖ ^ 2) / (2 * t) + ε := by
  have hs := h.2.2 p
  rw [← hg.coe_toReal h.1, ← hg.coe_toReal hp, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff, real_inner_smul_left, ← neg_sub b p, inner_neg_right] at hs
  have hm := mul_le_mul_of_nonneg_left hs ht.le
  rw [mul_add, ← mul_assoc t t⁻¹, mul_inv_cancel₀ ht.ne', one_mul] at hm
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity), ← sub_add_sub_cancel a b p,
    norm_add_sq_real]
  linarith only [hm]

theorem inexactProximal_average_le {x : ℕ → H} {e : ℕ → ℝ} {N : ℕ}
    (hg : IsProperFunction g) (hc : Convex ℝ (realEpigraph g))
    (ht : 0 < t) (hp : p ∈ effectiveDomain g) (hN : 0 < N)
    (hs : ∀ i < N, IsInexactProxStep g t (x i) (x (i + 1)) (e i)) :
    let z := iterateAverage (fun i => x (i + 1)) N
    z ∈ effectiveDomain g ∧ (g z).toReal - (g p).toReal ≤
      ‖x 0 - p‖ ^ 2 / (2 * t * N) + (∑ i ∈ range N, e i) / N := by
  intro z
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hf := (convex_realEpigraph_iff_on_domain hg).mp hc
  have hmem (i : ℕ) (hi : i ∈ range N) : x (i + 1) ∈ effectiveDomain g :=
    (hs i (mem_range.mp hi)).1
  have hw : ∑ _i ∈ range N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn.ne']
  have hz : z ∈ effectiveDomain g := by
    simpa only [z, iterateAverage, ← Finset.smul_sum] using
      hf.1.sum_mem (z := fun i => x (i + 1)) (fun _ _ => inv_nonneg.mpr hn.le) hw hmem
  have hj : N * (g z).toReal ≤ ∑ i ∈ range N, (g (x (i + 1))).toReal := by
    rw [← le_inv_mul_iff₀ hn]
    simpa only [z, iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      hf.map_sum_le (p := fun i => x (i + 1)) (fun _ _ => inv_nonneg.mpr hn.le) hw hmem
  have hsum := sum_range_le_of_telescope (k := N) (v := fun i => ‖x i - p‖ ^ 2 / (2 * t))
    (e := fun i => (g (x (i + 1))).toReal - (g p).toReal - e i) (fun i hi => by
      rw [← sub_div]
      exact (sub_le_iff_le_add.mpr ((hs i hi).gap_le hg ht hp)).trans
        (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)))
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hsum
  refine ⟨hz, ?_⟩
  rw [← div_div, ← add_div, le_div_iff₀ hn]
  linarith only [hj, hsum, show 0 ≤ ‖x N - p‖ ^ 2 / (2 * t) by positivity]

variable [FiniteDimensional ℝ H]

theorem isInexactProxStep_zero_iff (hg : IsProperFunction g) (hc : Convex ℝ (realEpigraph g))
    (hl : LowerSemicontinuous g) (ht : 0 < t) :
    IsInexactProxStep g t a b 0 ↔ prox g t a = b := by
  rw [IsInexactProxStep, epsilonSubdiff_zero, prox_eq_iff hg hc hl ht]

theorem IsInexactProxStep.norm_sub_prox_sq_le (h : IsInexactProxStep g t a b ε)
    (hg : IsProperFunction g) (hc : Convex ℝ (realEpigraph g))
    (hl : LowerSemicontinuous g) (ht : 0 < t) :
    ‖b - prox g t a‖ ^ 2 ≤ t * ε := by
  simpa only [smul_inv_smul₀ ht.ne', add_sub_cancel] using
    (prox_correction_of_mem_epsilonSubdiff hg hc hl h ht).2

end Optimlib
