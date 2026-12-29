module

public import Optimlib.Algorithm.FrankWolfeVariants
public import Optimlib.Analysis.Descent
import Optimlib.Variational.Hoffman
import Mathlib.Analysis.InnerProductSpace.ProdL2

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.FrankWolfe

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private noncomputable def weightMap (A : ι → H) :
    EuclideanSpace ℝ ι →L[ℝ] WithLp 2 (ℝ × H) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun w => WithLp.toLp 2 (∑ i, w i, barycenter A w.ofLp)
    map_add' := by
      intro w z
      simp [barycenter, add_smul, Finset.sum_add_distrib, ← WithLp.toLp_add, Prod.mk_add_mk]
    map_smul' := by
      intro r w
      simp [barycenter, mul_smul, ← Finset.smul_sum, ← Finset.mul_sum, ← WithLp.toLp_smul] }

private theorem sum_abs_le (a b : ι → ℝ) :
    ∑ i, |a i - b i| ≤ Real.sqrt (Fintype.card ι) *
      ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := by
  rw [EuclideanSpace.norm_eq]
  simpa [Real.norm_eq_abs] using
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => 1) (fun i => |a i - b i|)

theorem twice_inner_sub_barycenter_le {A : ι → H} {a b : ι → ℝ} {g : H} {s v : ι}
    (ha : IsWeights a) (hb : IsWeights b) (hs : IsFWAtom A g s) (hv : IsAwayAtom A a g v) :
    2 * ⟪g, barycenter A a - barycenter A b⟫ ≤
      (∑ i, |a i - b i|) * ⟪g, A v - A s⟫ := by
  have hi (i : ι) : 2 * (a i * ⟪g, A i⟫ - b i * ⟪g, A i⟫) ≤
      |a i - b i| * (⟪g, A v⟫ - ⟪g, A s⟫) + (a i - b i) * (⟪g, A v⟫ + ⟪g, A s⟫) := by
    rcases le_or_gt (a i) (b i) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (hs i) (sub_nonneg.mpr h)]
    · rw [abs_of_pos (sub_pos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_left (hv.2 i ((hb.1 i).trans_lt h))
        (sub_nonneg.mpr h.le)]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, Finset.sum_sub_distrib, ha.2, hb.2, sub_self, zero_mul, add_zero] at h
  rwa [inner_sub_right, inner_sub_right, inner_barycenter, inner_barycenter]

private theorem bound_of_quadratic {δ d μ K gap : ℝ} (hμ : 0 < μ) (hK : 0 < K)
    (h : 2 * δ ≤ K * d * gap - μ * d ^ 2) :
    2 * (4 * μ / K ^ 2) * δ ≤ gap ^ 2 := by
  rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hK)]
  linarith only [mul_le_mul_of_nonneg_left h hμ.le, sq_nonneg (K * gap - 2 * μ * d)]

variable [FiniteDimensional ℝ H]

theorem exists_weight_correction (A : ι → H) :
    ∃ K : ℝ, 0 < K ∧ ∀ p ∈ convexHull ℝ (Set.range A), ∀ a, IsWeights a →
      ∃ b, IsWeights b ∧ barycenter A b = p ∧
        ∑ i, |a i - b i| ≤ K * ‖barycenter A a - p‖ := by
  let e := (stdOrthonormalBasis ℝ (WithLp 2 (ℝ × H))).repr
  let B := -(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
  let T := e.toLinearIsometry.toContinuousLinearMap.comp (weightMap A)
  let rhs (p : H) := e (WithLp.toLp 2 (1, p))
  have mem (p : H) (w : EuclideanSpace ℝ ι) :
      w ∈ Mixed.polyhedron B 0 T (rhs p) ↔ IsWeights w.ofLp ∧ barycenter A w.ofLp = p := by
    change -w ≤ 0 ∧ e (WithLp.toLp 2 (∑ i, w i, barycenter A w.ofLp)) =
      e (WithLp.toLp 2 (1, p)) ↔ _
    rw [neg_nonpos, e.injective.eq_iff, (WithLp.toLp_injective 2).eq_iff, Prod.mk.injEq,
      ← and_assoc]
    rfl
  obtain ⟨M, hM, h⟩ := Mixed.exists_hoffman_infDist B T
  refine ⟨max (Real.sqrt (Fintype.card ι)) 1 * M, by positivity, fun p hp a ha => ?_⟩
  obtain ⟨c, hc⟩ := mem_convexHull_iff_exists_weights.mp hp
  have hne : (Mixed.polyhedron B 0 T (rhs p)).Nonempty :=
    ⟨WithLp.toLp 2 c, (mem p _).mpr hc⟩
  let w := WithLp.toLp 2 a
  obtain ⟨b, hb, he⟩ := Mixed.isClosed_polyhedron.exists_infDist_eq_dist hne w
  obtain ⟨hb₁, hb₂⟩ := (mem p b).mp hb
  have ht := h _ _ hne w
  rw [he, dist_eq_norm] at ht
  change ‖w - b‖ ≤ M * (‖(-w - 0)⁺‖ +
    ‖e (WithLp.toLp 2 (∑ i, a i, barycenter A a)) - e (WithLp.toLp 2 (1, p))‖) at ht
  have hw : 0 ≤ w := ha.1
  rw [sub_zero, posPart_eq_zero.mpr (neg_nonpos.mpr hw), norm_zero, zero_add,
    ← map_sub, e.norm_map, ha.2, WithLp.prod_norm_eq_of_L2] at ht
  simp at ht
  refine ⟨b.ofLp, hb₁, hb₂, (sum_abs_le a b.ofLp).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul (le_max_left _ _) ht (norm_nonneg _) (by positivity)

theorem geometric_bound_of_weight_correction {A : ι → H} {f : H → ℝ} {μ K : ℝ} {p : H}
    {a : ι → ℝ} {s v : ι} (hμ : 0 < μ) (hc : StrongConvexOn (convexHull ℝ (Set.range A)) μ f)
    (hp : p ∈ convexHull ℝ (Set.range A)) (ha : IsWeights a)
    (hd : DifferentiableAt ℝ f (barycenter A a))
    (hs : IsFWAtom A (gradient f (barycenter A a)) s)
    (hv : IsAwayAtom A a (gradient f (barycenter A a)) v)
    (hK : 0 < K) (hcor : ∃ b, IsWeights b ∧ barycenter A b = p ∧
      ∑ i, |a i - b i| ≤ K * ‖barycenter A a - p‖) :
    2 * (4 * μ / K ^ 2) * (f (barycenter A a) - f p) ≤
      ⟪gradient f (barycenter A a), A v - A s⟫ ^ 2 := by
  obtain ⟨b, hb, he, hle⟩ := hcor
  have hg : 0 ≤ ⟪gradient f (barycenter A a), A v - A s⟫ := by
    rw [inner_sub_right]
    exact sub_nonneg.mpr (hs v)
  have h := (twice_inner_sub_barycenter_le ha hb hs hv).trans (mul_le_mul_of_nonneg_right hle hg)
  rw [he] at h
  have hsc := add_inner_gradient_add_sq_le_of_strongConvexOn hc (ha.barycenter_mem A) hp hd
  rw [norm_sub_rev, ← neg_sub (barycenter A a) p, inner_neg_right] at hsc
  apply bound_of_quadratic (d := ‖barycenter A a - p‖) hμ hK
  linarith only [hsc, h]

theorem exists_geometric_bound (A : ι → H) {f : H → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hc : StrongConvexOn (convexHull ℝ (Set.range A)) μ f)
    (hd : ∀ x ∈ convexHull ℝ (Set.range A), DifferentiableAt ℝ f x) :
    ∃ μA : ℝ, 0 < μA ∧ ∀ p ∈ convexHull ℝ (Set.range A), ∀ (a : ι → ℝ), IsWeights a →
      ∀ (s v : ι), IsFWAtom A (gradient f (barycenter A a)) s →
      IsAwayAtom A a (gradient f (barycenter A a)) v →
        2 * μA * (f (barycenter A a) - f p) ≤
          ⟪gradient f (barycenter A a), A v - A s⟫ ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_weight_correction A
  exact ⟨4 * μ / K ^ 2, by positivity, fun p hp a ha _ _ hs hv =>
    geometric_bound_of_weight_correction hμ hc hp ha (hd _ (ha.barycenter_mem A)) hs hv hK
      (h p hp a ha)⟩

end Optimlib.FrankWolfe
