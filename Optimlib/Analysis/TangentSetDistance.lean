/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentSet
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Distance criteria for second-order tangent sets

The distance residual is divided by the square of the step, not by half its square.
Membership of the base point rules out the empty set, whose real-valued infimum
distance is zero. No closedness or nearest point is needed.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Optimlib

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem parabolic_dist_div_sq (y p q : F) {t : ℝ} (ht : 0 < t) :
    dist (y + (t ^ 2 / 2) • p) (y + (t ^ 2 / 2) • q) / t ^ 2 = dist p q / 2 := by
  rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_right_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ ht.ne')]

private theorem exists_secondOrder_approx {S : Set F} (hS : S.Nonempty) (y p : F)
    {t : ℝ} (ht : 0 < t) :
    ∃ q : F, y + (t ^ 2 / 2) • q ∈ S ∧
      dist q p ≤ (Metric.infDist (y + (t ^ 2 / 2) • p) S / t ^ 2 + t) * 2 := by
  have ht' : 0 < t ^ 2 / 2 := by positivity
  have hlt := lt_add_of_pos_right (Metric.infDist (y + (t ^ 2 / 2) • p) S) (pow_pos ht 3)
  obtain ⟨z, hz, hdist⟩ := (Metric.infDist_lt_iff hS).mp hlt
  let q := (t ^ 2 / 2)⁻¹ • (z - y)
  have hq : y + (t ^ 2 / 2) • q = z := by
    unfold q
    rw [smul_inv_smul₀ ht'.ne', add_sub_cancel]
  refine ⟨q, hq ▸ hz, ?_⟩
  rw [← div_le_iff₀ (by norm_num), dist_comm, ← parabolic_dist_div_sq y p q ht, hq]
  have hle := div_le_div_of_nonneg_right hdist.le (sq_nonneg t)
  rwa [add_div, pow_succ t 2, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht.ne')] at hle

/-- Along a given sequence of positive steps, the distance criterion is equivalent to
the existence of convergent accelerations for which the points are eventually feasible. -/
theorem exists_tendsto_secondOrder_iff_tendsto_infDist {S : Set F} {x d p : F}
    {h : ℕ → ℝ} (hx : x ∈ S) (hh : Tendsto h atTop (𝓝[>] 0)) :
    (∃ v : ℕ → F, Tendsto v atTop (𝓝 p) ∧
      ∀ᶠ i in atTop, x + h i • d + (h i ^ 2 / 2) • v i ∈ S) ↔
    Tendsto (fun i => Metric.infDist (x + h i • d + (h i ^ 2 / 2) • p) S / h i ^ 2)
      atTop (𝓝 0) := by
  obtain ⟨hh₀, hpos⟩ := tendsto_nhdsWithin_iff.mp hh
  constructor
  · rintro ⟨v, hv, hS⟩
    refine squeeze_zero' (Eventually.of_forall fun i =>
      div_nonneg Metric.infDist_nonneg (sq_nonneg _)) ?_ ?_
      (g := fun i => dist (v i) p / 2)
    · filter_upwards [hpos, hS] with i hi hsi
      rw [dist_comm, ← parabolic_dist_div_sq (x + h i • d) p (v i) hi]
      exact div_le_div_of_nonneg_right (Metric.infDist_le_dist_of_mem hsi) (sq_nonneg _)
    · simpa using (tendsto_iff_dist_tendsto_zero.mp hv).div_const 2
  · intro hlim
    choose! v hmem hdist using fun i (hi : 0 < h i) =>
      exists_secondOrder_approx (Set.nonempty_of_mem hx) (x + h i • d) p hi
    refine ⟨v, tendsto_iff_dist_tendsto_zero.mpr ?_, hpos.mono hmem⟩
    have hbound := (hlim.add hh₀).mul_const 2
    rw [zero_add, zero_mul] at hbound
    exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hpos.mono hdist) hbound

/-- The outer second-order tangent set uses a distance limit along some positive steps. -/
theorem mem_secondOrderTangentSet_iff_exists_tendsto_infDist {S : Set F} {x d p : F}
    (hx : x ∈ S) :
    p ∈ secondOrderTangentSet S x d ↔
      ∃ h : ℕ → ℝ, Tendsto h atTop (𝓝[>] 0) ∧
        Tendsto (fun i => Metric.infDist (x + h i • d + (h i ^ 2 / 2) • p) S / h i ^ 2)
          atTop (𝓝 0) :=
  exists_congr fun _ => and_congr_right fun hh =>
    exists_tendsto_secondOrder_iff_tendsto_infDist hx hh

/-- The inner second-order tangent set uses the full right-hand distance limit. -/
theorem mem_innerSecondOrderTangentSet_iff_tendsto_infDist {S : Set F} {x d p : F}
    (hx : x ∈ S) :
    p ∈ innerSecondOrderTangentSet S x d ↔
      Tendsto (fun h : ℝ => Metric.infDist (x + h • d + (h ^ 2 / 2) • p) S / h ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
  rw [Filter.tendsto_iff_seq_tendsto]
  exact forall_congr' fun _ => forall_congr' fun hh =>
    exists_tendsto_secondOrder_iff_tendsto_infDist hx hh

/-- A sequence tending to zero from above has a strictly decreasing positive subsequence. -/
theorem exists_strictAnti_subseq_of_tendsto_nhdsGT_zero {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝[>] 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (h ∘ φ) ∧ ∀ i, 0 < h (φ i) := by
  obtain ⟨φ, hφ, hp⟩ := extraction_of_eventually_atTop (tendsto_nhdsWithin_iff.mp hh).2
  obtain ⟨ψ, hψ, hi⟩ := strictMono_subseq_of_tendsto_atTop
    (tendsto_inv_nhdsGT_zero.comp (hh.comp hφ.tendsto_atTop))
  refine ⟨φ ∘ ψ, hφ.comp hψ, ?_, fun i => hp (ψ i)⟩
  intro i j hij
  exact (inv_lt_inv₀ (hp (ψ i)) (hp (ψ j))).mp (hi hij)

/-- Requiring strictly decreasing positive steps gives the same outer distance criterion. -/
theorem mem_secondOrderTangentSet_iff_exists_strictAnti_tendsto_infDist
    {S : Set F} {x d p : F} (hx : x ∈ S) :
    p ∈ secondOrderTangentSet S x d ↔
      ∃ h : ℕ → ℝ, StrictAnti h ∧ (∀ i, 0 < h i) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto (fun i => Metric.infDist (x + h i • d + (h i ^ 2 / 2) • p) S / h i ^ 2)
          atTop (𝓝 0) := by
  rw [mem_secondOrderTangentSet_iff_exists_tendsto_infDist hx]
  constructor
  · rintro ⟨h, hh, hlim⟩
    obtain ⟨φ, hφ, hm, hp⟩ := exists_strictAnti_subseq_of_tendsto_nhdsGT_zero hh
    exact ⟨h ∘ φ, hm, hp, (tendsto_nhdsWithin_iff.mp hh).1.comp hφ.tendsto_atTop,
      hlim.comp hφ.tendsto_atTop⟩
  · rintro ⟨h, _, hp, hh, hlim⟩
    exact ⟨h, tendsto_nhdsWithin_iff.mpr ⟨hh, .of_forall hp⟩, hlim⟩

end Optimlib
