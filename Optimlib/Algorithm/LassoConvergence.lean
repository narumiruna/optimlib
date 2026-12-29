module

public import Optimlib.Algorithm.IdentifiedConvergence
public import Optimlib.Algorithm.PolyhedralConvergence
public import Optimlib.Algorithm.ProjectedGradient
public import Optimlib.Duality.LassoScreening

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι : Type*} [Fintype ι] {r : ℝ}

theorem isPolyhedralFunction_lassoPenalty (ι : Type*) [Fintype ι] (hr : 0 ≤ r) :
    IsPolyhedralFunction (lassoPenalty r : EuclideanSpace ℝ ι → EReal) := by
  classical
  let a (s : ι → Bool) : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun j => if s j then r else -r)
  let X := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ ι) ℝ
  let T := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ ι) ℝ
  have rows := IsPolyhedralSet.of_forall (fun s => (innerSL ℝ (a s)).comp X - T) (fun _ => 0)
  unfold IsPolyhedralFunction
  convert rows using 1
  ext ⟨w, t⟩
  change (↑(r * ∑ j, |w j|) : EReal) ≤ ↑t ↔ ∀ s, ⟪a s, w⟫ - t ≤ 0
  simp only [EReal.coe_le_coe_iff, sub_nonpos, PiLp.inner_apply, Real.inner_apply, Finset.mul_sum]
  constructor
  · intro h s
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
    change (if s j then r else -r) * w j ≤ r * |w j|
    split
    · exact mul_le_mul_of_nonneg_left (le_abs_self _) hr
    · rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_le_abs _) hr
  · intro h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      (h (fun j => decide (0 ≤ w j)))
    change r * |w j| = (if decide (0 ≤ w j) then r else -r) * w j
    by_cases hj : 0 ≤ w j
    · simp [hj, abs_of_nonneg hj]
    · simp [hj, abs_of_neg (not_le.mp hj)]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  (B : EuclideanSpace ℝ ι →L[ℝ] K) (b : K) {t q e₀ : ℝ} {k : ℕ}
  {p w : EuclideanSpace ℝ ι}

noncomputable def lassoGapRateConstant (r e₀ : ℝ) : ℝ :=
  let C := 1 + ‖B‖ * ‖b‖ / r
  (1 + C ^ 2) * e₀ + 2 * ‖b‖ * C * Real.sqrt (2 * e₀)

variable [FiniteDimensional ℝ K]

theorem lassoScaledGap_le_geometric (hr : 0 < r)
    (hp : IsMinOn (lassoObjective B b r) univ p) (hq : q ∈ Ioo (0 : ℝ) 1) (he₀ : 0 ≤ e₀)
    (he : lassoObjective B b r w - lassoObjective B b r p ≤ q ^ k * e₀) :
    lassoScaledGap B b r w ≤ lassoGapRateConstant B b r e₀ * Real.sqrt q ^ k := by
  let e := lassoObjective B b r w - lassoObjective B b r p
  let C := 1 + ‖B‖ * ‖b‖ / r
  have hq₀ := hq.1.le
  have hq' : q ≤ Real.sqrt q :=
    Real.le_sqrt_of_sq_le (by rw [sq]; exact mul_le_of_le_one_right hq₀ hq.2.le)
  have h₁ : e ≤ Real.sqrt q ^ k * e₀ :=
    he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hq' k) he₀)
  have h₂ : Real.sqrt (2 * e) ≤ Real.sqrt (2 * e₀) * Real.sqrt q ^ k := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k, pow_mul, Real.sq_sqrt hq₀]
    exact (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)
  refine (lassoScaledGap_le B b hr w hp).trans ?_
  have hC : 0 ≤ C := by unfold C; positivity
  unfold lassoGapRateConstant
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 1 + C ^ 2))
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * ‖b‖ * C))).trans_eq (by
      dsimp only [C]
      ring)

theorem mem_lassoScreened_of_geometric [DecidableEq ι] (hr : 0 < r)
    (hp : IsMinOn (lassoObjective B b r) univ p) (hq : q ∈ Ioo (0 : ℝ) 1) (he₀ : 0 ≤ e₀)
    (he : lassoObjective B b r w - lassoObjective B b r p ≤ q ^ k * e₀) (j : ι)
    (hmargin : 2 * ‖B (EuclideanSpace.single j 1)‖ * Real.sqrt (2 * lassoGapRateConstant B b r e₀) *
      (q ^ (1 / 4 : ℝ)) ^ k < r - |⟪B (EuclideanSpace.single j 1), B p - b⟫|) :
    j ∈ lassoScreened B b r w := by
  have h₀ := hq.1
  have hq' : (q ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt q := by
    rw [← Real.rpow_mul_natCast h₀.le, Real.sqrt_eq_rpow]
    norm_num
  let D := lassoGapRateConstant B b r e₀
  have hD : 0 ≤ D := by unfold D lassoGapRateConstant; dsimp; positivity
  have hs : Real.sqrt (2 * lassoScaledGap B b r w) ≤ Real.sqrt (2 * D) * (q ^ (1 / 4 : ℝ)) ^ k := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm k, pow_mul, hq', mul_assoc]
    exact mul_le_mul_of_nonneg_left (lassoScaledGap_le_geometric B b hr hp hq he₀ he) (by norm_num)
  refine (lassoScreeningScore_le B b hr w hp j).trans_lt ?_
  rw [add_comm, ← lt_sub_iff_add_lt]
  rw [mul_assoc (2 * _)] at hmargin
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_lt hmargin

theorem lasso_proximalGradient_rate {x : ℕ → EuclideanSpace ℝ ι}
    (hr : 0 < r) (ht : 0 < t) (hLt : ‖B‖ ^ 2 * t ≤ 1)
    (hstep : ∀ k, x (k + 1) = proximalGradientStep (lassoSmooth B b) (lassoPenalty r) t (x k)) :
    let P := lassoObjective B b r
    ∃ p, IsMinOn P univ p ∧ ∃ α > 0, let q := 1 - min 1 (α * t / 2) / 2
      q ∈ Ioo (0 : ℝ) 1 ∧ ∀ k : ℕ, P (x k) - P p ≤ q ^ k * (P (x 0) - P p) ∧
        Metric.infDist (x k) (minimizers P univ) ≤
          Real.sqrt (2 * (P (x 0) - P p) / α) * Real.sqrt q ^ k := by
  intro P
  obtain ⟨p, hp⟩ := exists_lasso_minimizer B b hr
  have hs : StrongConvexOn univ 1 (halfSquaredDist b) :=
    isStronglyConvex_coe_iff.mp (isStronglyConvex_lassoLoss b)
  have hd : Differentiable ℝ (halfSquaredDist b) :=
    fun z => (hasGradientAt_halfSquaredDist b z).differentiableAt
  have hlip : LipschitzWith 1 (gradient (halfSquaredDist b)) := by
    rw [show gradient (halfSquaredDist b) = fun z => z - b from
      funext fun z => (hasGradientAt_halfSquaredDist b z).gradient]
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [dist_eq_norm]
  have hdom : effectiveDomain (lassoPenalty r : EuclideanSpace ℝ ι → EReal) = univ :=
    effectiveDomain_coe _
  have hx : x 0 ∈ compositeSublevel (lassoSmooth B b) (lassoPenalty r) (P (x 0)) :=
    ⟨hdom.symm ▸ mem_univ _, by rw [compositeValue_lassoSmooth]⟩
  obtain ⟨α, hα, _, hrate⟩ := polyhedral_proximalGradient_rate B zero_lt_one hs hd hlip
    (isProperFunction_lassoPenalty ι r) (isPolyhedralFunction_lassoPenalty ι hr.le)
    ((mem_minimizers_lassoSmooth_iff B b r p).mpr hp) ht (by simpa using hLt) hx hstep
  refine ⟨p, hp, α, hα, ⟨?_, sub_lt_self _ (by positivity)⟩, ?_⟩
  · linarith only [min_le_left 1 (α * t / 2)]
  · rw [show halfSquaredDist b ∘ B = lassoSmooth B b from rfl,
      compositeValue_lassoSmooth, hdom] at hrate
    exact hrate

end Optimlib
