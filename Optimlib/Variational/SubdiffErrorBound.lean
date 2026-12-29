module

public import Optimlib.Convex.Biconjugate
public import Optimlib.Optimality.QuadraticGrowth
public import Optimlib.Variational.MetricRegularity
import Optimlib.Algorithm.DouglasRachford
import Optimlib.Convex.SubdiffApproximation

@[expose] public section

set_option autoImplicit false

open Metric Set

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] {f : H → EReal} {p x : H} {α κ : ℝ}

def HasLocalQuadraticGrowth (f : H → EReal) (p : H) (α : ℝ) : Prop :=
  IsMinOn f univ p ∧ 0 < α ∧ ∃ r > 0, ∀ x, dist x p < r →
    f p + ↑(α * infDist x {y | IsMinOn f univ y} ^ 2 / 2 : ℝ) ≤ f x

omit [NormedAddCommGroup H] in
private theorem min_mem_domain (hf : IsProperFunction f) (hp : IsMinOn f univ p) :
    p ∈ effectiveDomain f := by
  obtain ⟨y, hy⟩ := hf.nonempty
  exact ne_top_of_le_ne_top hy (hp (mem_univ y))

theorem HasLocalQuadraticGrowth.hasQuadraticGrowthOn (hg : HasLocalQuadraticGrowth f p α)
    (hf : IsProperFunction f) (hs : {y | IsMinOn f univ y} = {p}) :
    HasQuadraticGrowthOn (fun x => (f x).toReal) (effectiveDomain f) p := by
  obtain ⟨hp, hα, r, hr, h⟩ := hg
  have hp' := min_mem_domain hf hp
  refine ⟨hp', α / 2, half_pos hα, mem_nhdsWithin_iff.mpr ⟨r, hr, ?_⟩⟩
  rintro x ⟨hx, hx'⟩
  have hg := h x hx
  rw [hs, infDist_singleton, dist_eq_norm, ← hf.coe_toReal hp', ← hf.coe_toReal hx',
    ← EReal.coe_add, EReal.coe_le_coe_iff, ← div_mul_eq_mul_div] at hg
  exact hg

theorem HasLocalQuadraticGrowth.infDist_le_of_approxMin (hg : HasLocalQuadraticGrowth f p α)
    (hf : IsProperFunction f) :
    ∃ r > 0, ∀ ⦃x : H⦄ ⦃ε : ℝ⦄, dist x p < r → f x ≤ f p + ε →
      infDist x {y | IsMinOn f univ y} ≤ Real.sqrt (2 * ε / α) := by
  obtain ⟨hp, hα, r, hr, h⟩ := hg
  refine ⟨r, hr, fun x ε hx hε => Real.le_sqrt_of_sq_le ((le_div_iff₀ hα).mpr ?_)⟩
  have hgap := (h x hx).trans hε
  rw [← hf.coe_toReal (min_mem_domain hf hp), ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hgap
  linarith only [hgap]

variable [InnerProductSpace ℝ H]

private theorem subdiff_bound_iff (hf : IsProperFunction f) (hp : IsMinOn f univ p) (hκ : 0 < κ) :
    infEDist x {y | 0 ∈ convexSubdiff f y} ≤ ENNReal.ofReal κ * infEDist 0 (convexSubdiff f x) ↔
      ∀ v ∈ convexSubdiff f x, infDist x {y | IsMinOn f univ y} ≤ κ * ‖v‖ := by
  have hne := (ENNReal.ofReal_pos.mpr hκ).ne'
  simp_rw [zero_mem_convexSubdiff_iff hf]
  rw [mul_comm, ← ENNReal.div_le_iff_le_mul (.inl hne) (.inl ENNReal.ofReal_ne_top), le_infEDist]
  refine forall_congr' fun v => forall_congr' fun _ => ?_
  rw [ENNReal.div_le_iff_le_mul (.inl hne) (.inl ENNReal.ofReal_ne_top), mul_comm,
    edist_dist, dist_zero_left, ← ENNReal.ofReal_mul hκ.le,
    ← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hκ.le (norm_nonneg v)), infDist,
    ENNReal.ofReal_toReal (infEDist_ne_top ⟨p, hp⟩)]

theorem HasLocalQuadraticGrowth.metricSubregularAt (hg : HasLocalQuadraticGrowth f p α)
    (hf : IsProperFunction f) : MetricSubregularAt (convexSubdiff f) p 0 (2 / α) := by
  obtain ⟨hp, hα, r, hr, h⟩ := hg
  have hκ := div_pos two_pos hα
  refine ⟨(zero_mem_convexSubdiff_iff hf p).mpr hp, hκ, r, hr, fun x hx =>
    (subdiff_bound_iff hf hp hκ).mpr fun v hv => ?_⟩
  let S := {y | IsMinOn f univ y}
  have hgap : α * infDist x S ^ 2 / 2 ≤ ‖v‖ * infDist x S := by
    apply ((isGLB_infDist (s := S) ⟨p, hp⟩).mul_left (norm_nonneg v)).2
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have hle := (add_le_add (h x hx) le_rfl).trans ((hv.2.2 y).trans (hy (mem_univ p)))
    rw [← hf.coe_toReal (min_mem_domain hf hp), ← EReal.coe_add, ← EReal.coe_add,
      EReal.coe_le_coe_iff, ← neg_sub x y, inner_neg_right] at hle
    dsimp only [S]
    rw [dist_eq_norm]
    exact le_trans (by linarith only [hle]) (real_inner_le_norm v (x - y))
  change infDist x S ≤ _
  rcases (infDist_nonneg (x := x) (s := S)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hκ.le (norm_nonneg v)
  rw [div_mul_eq_mul_div, le_div_iff₀ hα]
  apply le_of_mul_le_mul_right _ hz
  linarith only [hgap]

variable [FiniteDimensional ℝ H]

theorem MetricSubregularAt.hasLocalQuadraticGrowth (h : MetricSubregularAt (convexSubdiff f) p 0 κ)
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    HasLocalQuadraticGrowth f p (1 / (2 * κ)) := by
  obtain ⟨hp, hκ, r, hr, hb⟩ := h
  have hm := (zero_mem_convexSubdiff_iff hf p).mp hp
  have hfix : prox f κ p = p := by rw [prox_eq_iff hf hc hl hκ, sub_self, smul_zero]; exact hp
  refine ⟨hm, by positivity, r, hr, fun x hx => ?_⟩
  let z := prox f κ x
  have hz : dist z p < r := by
    have hle := (isFirmlyNonexpansive_prox hf hc hl hκ).lipschitz.dist_le_mul x p
    rw [hfix, NNReal.coe_one, one_mul] at hle
    exact hle.trans_lt hx
  have hv := prox_mem_convexSubdiff hf hc hl hκ x
  let S := {y | IsMinOn f univ y}
  have hdist : infDist x S ≤ 2 * ‖x - z‖ := by
    have hle := (subdiff_bound_iff hf hm hκ).mp (hb z hz) _ hv
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hκ).le, mul_inv_cancel_left₀ hκ.ne'] at hle
    refine (infDist_le_infDist_add_dist (y := z)).trans ?_
    rw [dist_eq_norm, two_mul]
    exact add_le_add hle le_rfl
  refine le_trans ?_ (hv.2.2 x)
  refine add_le_add (hm (mem_univ z)) (EReal.coe_le_coe ?_)
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hs := (sq_le_sq₀ infDist_nonneg (by positivity)).mpr hdist
  field_simp
  linarith only [hs]

theorem exists_hasLocalQuadraticGrowth_iff_metricSubregularAt (hf : IsProperFunction f)
    (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    (∃ α, HasLocalQuadraticGrowth f p α) ↔ ∃ κ, MetricSubregularAt (convexSubdiff f) p 0 κ :=
  ⟨fun ⟨_, hg⟩ => ⟨_, hg.metricSubregularAt hf⟩,
    fun ⟨_, h⟩ => ⟨_, h.hasLocalQuadraticGrowth hf hc hl⟩⟩

theorem MetricSubregularAt.infDist_le_of_approxMin (h : MetricSubregularAt (convexSubdiff f) p 0 κ)
    (hf : IsProperFunction f) (hc : Convex ℝ (realEpigraph f)) (hl : LowerSemicontinuous f) :
    ∃ r > 0, ∀ ⦃x : H⦄ ⦃ε δ : ℝ⦄, 0 ≤ ε → 0 < δ → dist x p + δ < r → f x ≤ f p + ε →
      infDist x {y | IsMinOn f univ y} ≤ δ + κ * ε / δ := by
  obtain ⟨hp, hκ, r, hr, hb⟩ := h
  have hm := (zero_mem_convexSubdiff_iff hf p).mp hp
  refine ⟨r, hr, fun x ε δ hε hδ hx hxε => ?_⟩
  have hx' : ∀ z, f x ≤ f z + ε := fun z => hxε.trans (add_le_add (hm (mem_univ z)) le_rfl)
  obtain ⟨y, v, hv, hy, hnorm⟩ := exists_mem_convexSubdiff_of_epsilon_min hf hc hl hx' hε hδ
  rw [← dist_eq_norm] at hy
  have hyr : dist y p < r := (dist_triangle y x p).trans_lt (by linarith only [hx, hy])
  have hdist := (subdiff_bound_iff hf hm hκ).mp (hb y hyr) v hv
  refine (infDist_le_infDist_add_dist (y := y)).trans ?_
  rw [dist_comm, add_comm, mul_div_assoc]
  exact add_le_add hy (hdist.trans (mul_le_mul_of_nonneg_left hnorm hκ.le))

end Optimlib
