/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# One-point extension in a real Hilbert space

For finitely many constraints, maximize a quadratic function on the convex hull of the
lifted image points. The weighted variance identity bounds the maximum, and the slopes
towards the vertices give the individual ball constraints. For arbitrary families, use
the Riesz isometry and weak-star compactness of dual balls.
-/

@[expose] public section

set_option autoImplicit false

open Filter
open scoped RealInnerProductSpace Topology

namespace Optimlib

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Compare the maximum with points a fraction `t` of the way towards a vertex.
Cancel the positive factor `t` and take the right limit at zero. -/
private theorem vertex_bound (r b : H) (c d : ℝ)
    (hmax : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (1 - t) * c + t * (‖b‖ ^ 2 - d ^ 2) - ‖(1 - t) • r + t • b‖ ^ 2 ≤ c - ‖r‖ ^ 2) :
    ‖r - b‖ ^ 2 - d ^ 2 ≤ c - ‖r‖ ^ 2 := by
  suffices h : ‖r - b‖ ^ 2 - d ^ 2 ≤ (c - ‖r‖ ^ 2) + 0 * ‖r - b‖ ^ 2 by simpa using h
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto (tendsto_const_nhds.add (ht.mul_const _)) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t h
  apply (mul_le_mul_iff_right₀ h.1).mp
  have hm := hmax t h
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hm
  rw [norm_sub_sq_real]
  linarith only [hm]

/-- The weighted mean squared distance between two samples is twice the variance. -/
private theorem weighted_pairwise_sq (s : Finset ι) (w : ι → ℝ) (hw : ∑ i ∈ s, w i = 1)
    (p : ι → H) :
    (∑ i ∈ s, w i * ∑ j ∈ s, w j * ‖p i - p j‖ ^ 2) =
      2 * ((∑ i ∈ s, w i * ‖p i‖ ^ 2) - ‖∑ i ∈ s, w i • p i‖ ^ 2) := by
  have h (x : H) : (∑ j ∈ s, w j * ‖x - p j‖ ^ 2) =
      ‖x‖ ^ 2 - 2 * ⟪x, ∑ j ∈ s, w j • p j⟫ + ∑ j ∈ s, w j * ‖p j‖ ^ 2 := by
    simp_rw [norm_sub_sq_real, mul_add, mul_sub, mul_left_comm _ (2 : ℝ) _]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul,
      ← Finset.mul_sum]
    simp_rw [inner_sum, real_inner_smul_right]
  simp_rw [h, mul_add, mul_sub, mul_left_comm _ (2 : ℝ) _]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul,
    ← Finset.mul_sum, ← real_inner_self_eq_norm_sq (∑ i ∈ s, w i • p i), sum_inner]
  simp_rw [real_inner_smul_left]
  ring

/-- A maximizer on the lifted convex hull projects to a common point of the balls. -/
private theorem finite_extension_point [Finite ι] [Nonempty ι] (a b : ι → H)
    (hab : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) (z : H) :
    ∃ r : H, ∀ i, ‖r - b i‖ ≤ ‖z - a i‖ := by
  let p := fun i => (b i, ‖b i‖ ^ 2 - ‖z - a i‖ ^ 2)
  let F := fun q : H × ℝ => q.2 - ‖q.1‖ ^ 2
  have hc : Continuous F := by
    unfold F
    fun_prop
  obtain ⟨q, hq, hm⟩ := ((Set.finite_range p).isCompact_convexHull ℝ).exists_isMaxOn
    ((Set.range_nonempty p).mono (subset_convexHull ℝ _)) hc.continuousOn
  -- Pairwise contraction bounds the variance of the images by that of the inputs.
  have hF : F q ≤ 0 := by
    rw [convexHull_range_eq_exists_affineCombination] at hq
    obtain ⟨s, w, hw, hsum, rfl⟩ := hq
    have hs : (∑ i ∈ s, w i * ∑ j ∈ s, w j * ‖b i - b j‖ ^ 2) ≤
        ∑ i ∈ s, w i * ∑ j ∈ s, w j * ‖(z - a i) - (z - a j)‖ ^ 2 := by
      refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (hw j hj)) (hw i hi)
      rw [sub_sub_sub_cancel_left, norm_sub_rev (a j)]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hab i j)
    rw [weighted_pairwise_sq s w hsum b,
      weighted_pairwise_sq s w hsum (fun i => z - a i)] at hs
    rw [Finset.affineCombination_eq_linear_combination s p w hsum]
    simp only [F, p, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_sub, Finset.sum_sub_distrib]
    linarith only [hs, sq_nonneg ‖∑ i ∈ s, w i • (z - a i)‖]
  refine ⟨q.1, fun i => ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply sub_nonpos.mp
  refine le_trans (vertex_bound _ _ _ _ ?_) hF
  intro t ht
  exact hm (convex_convexHull ℝ _ hq (subset_convexHull ℝ _ (Set.mem_range_self i))
    (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel _ _))

/-- A nonexpansive assignment `a i ↦ b i` extends to a new input `z` with the same
Lipschitz constant. The index type may be empty, infinite, or contain repeated inputs. -/
theorem exists_lipschitz_extension_point [CompleteSpace H] (a b : ι → H)
    (hab : ∀ i j, ‖b i - b j‖ ≤ ‖a i - a j‖) (z : H) :
    ∃ r : H, ∀ i, ‖r - b i‖ ≤ ‖z - a i‖ := by
  classical
  obtain h | h := isEmpty_or_nonempty ι
  · exact ⟨0, fun i => isEmptyElim i⟩
  obtain ⟨i₀⟩ := h
  -- In the weak dual, each constraint is closed and any one of them is compact.
  let D := InnerProductSpace.toDual ℝ H
  let B := fun i => WeakDual.toStrongDual ⁻¹' Metric.closedBall (D (b i)) ‖z - a i‖
  have hB (r : H) (i : ι) :
      WeakDual.toStrongDual.symm (D r) ∈ B i ↔ ‖r - b i‖ ≤ ‖z - a i‖ := by
    simp only [B, Set.mem_preimage, LinearEquiv.apply_symm_apply, Metric.mem_closedBall,
      D.dist_map, dist_eq_norm]
  have hI : (B i₀ ∩ ⋂ i, B i).Nonempty := by
    apply (WeakDual.isCompact_closedBall (D (b i₀)) ‖z - a i₀‖).inter_iInter_nonempty B
      (fun i => WeakDual.isClosed_closedBall _ _)
    intro s
    let t := insert i₀ s
    have hi₀ : i₀ ∈ t := Finset.mem_insert_self _ _
    have : Nonempty t := ⟨⟨i₀, hi₀⟩⟩
    obtain ⟨r, hr⟩ := finite_extension_point (fun i : t => a i) (fun i : t => b i)
      (fun i j => hab i j) z
    refine ⟨WeakDual.toStrongDual.symm (D r), (hB r i₀).mpr (hr ⟨i₀, hi₀⟩), ?_⟩
    exact Set.mem_iInter₂.mpr fun i hi => (hB r i).mpr (hr ⟨i, Finset.mem_insert_of_mem hi⟩)
  obtain ⟨u, _, hu⟩ := hI
  refine ⟨D.symm (WeakDual.toStrongDual u), fun i => (hB _ i).mp ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  exact Set.mem_iInter.mp hu i

end Optimlib
