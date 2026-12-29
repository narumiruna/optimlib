module

public import Optimlib.Algorithm.PrimalDualConvergence
public import Optimlib.Algorithm.Subgradient

@[expose] public section

set_option autoImplicit false

open Finset
open scoped NNReal RealInnerProductSpace

namespace Optimlib

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {f : H → EReal} {g : K → EReal} {h : H → ℝ} {A : H →L[ℝ] K} {L : ℝ≥0}
  {τ σ : ℝ} {x p a : H} {y q b : K} {X : Set H} {Y : Set K} {N : ℕ}

noncomputable def primalDualGapConstant (A : H →L[ℝ] K) (τ σ : ℝ)
    (X : Set H) (Y : Set K) (x : H) (y : K) : ℝ :=
  ((τ⁻¹ + ‖A‖) * Metric.diam (insert x X) ^ 2 +
    (σ⁻¹ + ‖A‖) * Metric.diam (insert y Y) ^ 2) / 2

private theorem primalDualEnergy_le_gapConstant (hτ : 0 < τ) (hσ : 0 < σ)
    (hX : Bornology.IsBounded X) (hY : Bornology.IsBounded Y) (ha : a ∈ X) (hb : b ∈ Y) :
    primalDualEnergy A τ σ (x - a) (y - b) / 2 ≤ primalDualGapConstant A τ σ X Y x y := by
  have hx := Metric.dist_le_diam_of_mem (hX.insert x) (Set.mem_insert_self _ _)
    (Set.mem_insert_of_mem _ ha)
  have hy := Metric.dist_le_diam_of_mem (hY.insert y) (Set.mem_insert_self _ _)
    (Set.mem_insert_of_mem _ hb)
  rw [dist_eq_norm] at hx hy
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (primalDualEnergy_le A τ σ _ _).trans (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (by positivity))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (by positivity)))

private theorem primalDual_average_jensen {S : Set H} {F : H → ℝ} {u : ℕ → H}
    (hc : ConvexOn ℝ S F) (hN : 0 < N) (hu : ∀ i < N, u (i + 1) ∈ S) :
    let z := iterateAverage (fun i => u (i + 1)) N
    z ∈ S ∧ N * F z ≤ ∑ i ∈ range N, F (u (i + 1)) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw : ∑ _i ∈ range N, (N : ℝ)⁻¹ = 1 := by simp [nsmul_eq_mul, hn.ne']
  have hm (i : ℕ) (hi : i ∈ range N) := hu i (mem_range.mp hi)
  constructor
  · simpa only [iterateAverage, ← Finset.smul_sum] using hc.1.sum_mem (z := fun i => u (i + 1))
      (fun _ _ => inv_nonneg.mpr hn.le) hw hm
  · rw [← le_inv_mul_iff₀ hn]
    simpa only [iterateAverage, ← Finset.smul_sum, smul_eq_mul, mul_sum] using
      hc.map_sum_le (p := fun i => u (i + 1)) (fun _ _ => inv_nonneg.mpr hn.le) hw hm

variable [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]

theorem IsPrimalDualStep.saddle_le (hs : IsPrimalDualStep f g h A τ σ x y p q)
    (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hlt : (L : ℝ) < τ⁻¹ - σ * ‖A‖ ^ 2)
    (ha : a ∈ effectiveDomain f) (hb : b ∈ effectiveDomain (fenchelConjugate g)) :
    saddleValue f g h A p b - saddleValue f g h A a q ≤
      primalDualEnergy A τ σ (x - a) (y - b) / 2 - primalDualEnergy A τ σ (p - a) (q - b) / 2 := by
  have hu := descent_lemma (x := x) (y := p) (fun z _ => hd.differentiable_h z)
    hd.lipschitz_grad.lipschitzOnWith
  have hl := add_inner_gradient_le_of_convexOn hd.convex_h (Set.mem_univ x) (Set.mem_univ a)
    (hd.differentiable_h x)
  have hstep := hs.linearized_le hd hτ hσ ha hb
  rw [norm_sub_rev] at hu
  simp only [inner_sub_right] at hu hl hstep
  obtain ⟨c, hc, hm⟩ := primalDualEnergy_lower_bound hσ hlt
  unfold saddleValue
  linarith only [hu, hl, hstep, hm (x - p) (y - q), mul_nonneg hc.le (sq_nonneg ‖(x - p, y - q)‖)]

omit [FiniteDimensional ℝ K] in
private theorem convexOn_saddle_primal (hd : IsPrimalDualProblem f g h L) (A : H →L[ℝ] K) (b : K) :
    ConvexOn ℝ (effectiveDomain f) (fun z => saddleValue f g h A z b) := by
  have hf := (convex_realEpigraph_iff_on_domain hd.proper_f).mp hd.convex_f
  refine ⟨hf.1, ?_⟩
  intro u hu v hv r s hr hs hrs
  have h₁ := hf.2 hu hv hr hs hrs
  have h₂ := hd.convex_h.2 (Set.mem_univ u) (Set.mem_univ v) hr hs hrs
  simp only [saddleValue, map_add, map_smul, inner_add_left, real_inner_smul_left,
    smul_eq_mul] at h₁ h₂ ⊢
  linarith only [h₁, h₂, congrArg (· * (fenchelConjugate g b).toReal) hrs]

private theorem convexOn_neg_saddle_dual (hd : IsPrimalDualProblem f g h L) (A : H →L[ℝ] K) (a : H) :
    ConvexOn ℝ (effectiveDomain (fenchelConjugate g)) (fun z => -saddleValue f g h A a z) := by
  have hg := (convex_realEpigraph_iff_on_domain
    (hd.proper_g.fenchelConjugate hd.convex_g hd.closed_g)).mp (convex_realEpigraph_fenchelConjugate g)
  refine ⟨hg.1, ?_⟩
  intro u hu v hv r s hr hs hrs
  have h₁ := hg.2 hu hv hr hs hrs
  simp only [saddleValue, inner_add_right, real_inner_smul_right, smul_eq_mul] at h₁ ⊢
  linarith only [h₁, congrArg (· * ((f a).toReal + h a)) hrs]

variable {u : ℕ → H} {v : ℕ → K}

theorem primalDual_average_le (hd : IsPrimalDualProblem f g h L) (hτ : 0 < τ) (hσ : 0 < σ)
    (hlt : (L : ℝ) < τ⁻¹ - σ * ‖A‖ ^ 2) (ha : a ∈ effectiveDomain f)
    (hb : b ∈ effectiveDomain (fenchelConjugate g)) (hN : 0 < N)
    (hs : ∀ i < N, IsPrimalDualStep f g h A τ σ (u i) (v i) (u (i + 1)) (v (i + 1))) :
    let p := iterateAverage (fun i => u (i + 1)) N
    let q := iterateAverage (fun i => v (i + 1)) N
    p ∈ effectiveDomain f ∧ q ∈ effectiveDomain (fenchelConjugate g) ∧
      saddleValue f g h A p b - saddleValue f g h A a q ≤
        primalDualEnergy A τ σ (u 0 - a) (v 0 - b) / (2 * N) := by
  have hm (i : ℕ) (hi : i < N) := (hs i hi).mem hd hτ hσ
  obtain ⟨hp, h₁⟩ := primalDual_average_jensen (u := u) (convexOn_saddle_primal hd A b) hN
    (fun i hi => (hm i hi).1)
  obtain ⟨hq, h₂⟩ := primalDual_average_jensen (u := v) (convexOn_neg_saddle_dual hd A a) hN
    (fun i hi => (hm i hi).2)
  have ht := sum_range_le_of_telescope (k := N)
    (e := fun i => saddleValue f g h A (u (i + 1)) b - saddleValue f g h A a (v (i + 1)))
    (v := fun i => primalDualEnergy A τ σ (u i - a) (v i - b) / 2)
    (fun i hi => (hs i hi).saddle_le hd hτ hσ hlt ha hb)
  have hn := primalDualEnergy_nonneg hσ (L.coe_nonneg.trans_lt hlt) (u N - a) (v N - b)
  rw [sum_sub_distrib] at ht
  rw [sum_neg_distrib] at h₂
  refine ⟨hp, hq, (le_div_iff₀ (by positivity)).mpr ?_⟩
  linarith only [h₁, h₂, ht, hn]

theorem primalDual_restrictedSaddleGap_le (hd : IsPrimalDualProblem f g h L)
    (hτ : 0 < τ) (hσ : 0 < σ) (hlt : (L : ℝ) < τ⁻¹ - σ * ‖A‖ ^ 2)
    (hX : X.Nonempty) (hY : Y.Nonempty) (hXb : Bornology.IsBounded X) (hYb : Bornology.IsBounded Y)
    (hXf : X ⊆ effectiveDomain f) (hYg : Y ⊆ effectiveDomain (fenchelConjugate g)) (hN : 0 < N)
    (hs : ∀ i < N, IsPrimalDualStep f g h A τ σ (u i) (v i) (u (i + 1)) (v (i + 1))) :
    let p := iterateAverage (fun i => u (i + 1)) N
    let q := iterateAverage (fun i => v (i + 1)) N
    p ∈ effectiveDomain f ∧ q ∈ effectiveDomain (fenchelConjugate g) ∧
      restrictedSaddleGap f g h A X Y p q ≤
        ↑(primalDualGapConstant A τ σ X Y (u 0) (v 0) / N) := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨b, hb⟩ := hY
  obtain ⟨hp, hq, _⟩ := primalDual_average_le hd hτ hσ hlt (hXf ha) (hYg hb) hN hs
  refine ⟨hp, hq, restrictedSaddleGap_le_iff.mpr fun r hr s hs' => EReal.coe_le_coe_iff.mpr ?_⟩
  apply (primalDual_average_le hd hτ hσ hlt (hXf hr) (hYg hs') hN hs).2.2.trans
  rw [← div_div]
  exact div_le_div_of_nonneg_right (primalDualEnergy_le_gapConstant hτ hσ hXb hYb hr hs')
    (Nat.cast_nonneg _)

end Optimlib
