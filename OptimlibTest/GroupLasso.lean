import Optimlib

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.GroupLasso

theorem singleton_groups {ι : Type*} [Fintype ι] {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (z : EuclideanSpace ℝ ι) :
    (groupLassoPenalty (fun _ : ι => r) : EuclideanSpace ℝ ι → EReal) = lassoPenalty r ∧
      ∀ i, prox (lassoPenalty r) t z i = softThreshold (t * r) (z i) := by
  have he : (groupLassoPenalty (fun _ : ι => r) : EuclideanSpace ℝ ι → EReal) = lassoPenalty r := by
    funext w
    rw [groupLassoPenalty_apply, lassoPenalty, ← Finset.mul_sum]
    rfl
  refine ⟨he, fun i => ?_⟩
  rw [← he, prox_groupLassoPenalty_apply (fun _ => hr) ht,
    blockSoftThreshold_real (mul_pos ht hr).le]

theorem empty_groups (B : EuclideanSpace ℝ (Fin 0) →L[ℝ] ℝ) (r : Fin 0 → ℝ) :
    ∃ p, IsMinOn (groupLassoObjective B 1 r) univ p :=
  exists_groupLasso_minimizer B 1 (fun i => Fin.elim0 i)

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Blocks := PiLp 2 (fun _ : Fin 2 => Plane)

private noncomputable def v : Plane := !₂[3, 4]
private noncomputable def u : Blocks := WithLp.toLp 2 ![v, 0]
private noncomputable def z : Blocks := WithLp.toLp 2 ![v, v]
private noncomputable def r : Fin 2 → ℝ := ![5, 2]

private theorem hr (i : Fin 2) : 0 < r i := by
  fin_cases i <;> norm_num [r]

private theorem norm_v : ‖v‖ = 5 := by
  rw [← sq_eq_sq₀ (norm_nonneg v) (by norm_num : (0 : ℝ) ≤ 5), EuclideanSpace.norm_sq_eq]
  norm_num [v, Fin.sum_univ_two]

theorem zero_and_threshold :
    prox (groupLassoPenalty r) 1 u = 0 := by
  apply PiLp.ext
  intro i
  rw [prox_groupLassoPenalty_apply hr one_pos]
  fin_cases i <;> norm_num [u, r, blockSoftThreshold, norm_v]

private abbrev Mixed (i : Fin 2) := EuclideanSpace ℝ (Fin (i.val + 1))

theorem mixed_blocks :
    let w := PiLp.single 2 (β := Mixed) 0 (EuclideanSpace.single 0 (-1)) +
      PiLp.single 2 (β := Mixed) 1 v
    let y := prox (groupLassoPenalty r) (1 / 2) w
    y 0 = 0 ∧ y 1 = (4 / 5 : ℝ) • v := by
  intro w y
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  unfold y
  rw [prox_groupLassoPenalty_apply hr ht, prox_groupLassoPenalty_apply hr ht]
  have hw₀ : ‖w 0‖ = 1 := by simp [w, EuclideanSpace.single]
  have hw₁ : w 1 = v := by simp [w]
  have hw₁n : ‖w 1‖ = 5 := by rw [hw₁]; exact norm_v
  rw [blockSoftThreshold, blockSoftThreshold, hw₀, hw₁n, hw₁]
  norm_num [r]

theorem not_coordinatewise :
    let y := prox (groupLassoPenalty r) 1 z 1
    y = !₂[9 / 5, 12 / 5] ∧ y ≠ !₂[softThreshold 2 3, softThreshold 2 4] := by
  intro y
  have he : y = !₂[9 / 5, 12 / 5] := by
    unfold y
    rw [prox_groupLassoPenalty_apply hr one_pos]
    norm_num [z, r, blockSoftThreshold, norm_v]
    apply PiLp.ext
    intro j
    fin_cases j <;> norm_num [v]
  refine ⟨he, fun h => ?_⟩
  rw [he] at h
  have h0 := congrArg (fun w : Plane => w 0) h
  norm_num [softThreshold] at h0

theorem dual_ball_and_alignment :
    fenchelConjugate (groupLassoPenalty r) u = 0 ∧
      fenchelConjugate (groupLassoPenalty r) z = ⊤ ∧
      u ∈ convexSubdiff (groupLassoPenalty r) u ∧
      -u ∉ convexSubdiff (groupLassoPenalty r) u := by
  rw [fenchelConjugate_groupLassoPenalty hr, fenchelConjugate_groupLassoPenalty hr,
    mem_convexSubdiff_groupLassoPenalty_iff hr, mem_convexSubdiff_groupLassoPenalty_iff hr]
  refine ⟨convexIndicator_of_mem ?_, convexIndicator_of_notMem ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [u, r, norm_v]
  · intro hz
    have h := hz 1
    norm_num [z, r, norm_v] at h
  · intro i
    rw [real_inner_self_eq_norm_sq]
    fin_cases i <;> norm_num [u, r, norm_v]
  · intro h
    have h0 := (h 0).2
    rw [PiLp.neg_apply, inner_neg_left, real_inner_self_eq_norm_sq] at h0
    norm_num [u, r, norm_v] at h0

theorem zero_design_rate {k : ℕ} (hk : 0 < k) :
    let x := fun j => (prox (groupLassoPenalty r) (1 / 2))^[j] z
    groupLassoObjective (0 : Blocks →L[ℝ] ℝ) 0 r (x k) ≤ 50 / k := by
  intro x
  have hp : IsMinOn (groupLassoObjective (0 : Blocks →L[ℝ] ℝ) 0 r) univ 0 := by
    refine isMinOn_iff.mpr fun w _ => ?_
    norm_num [groupLassoObjective, r]
    positivity
  have ht : (0 : ℝ) < 1 / 2 := by norm_num
  have h := groupLasso_gap_le (0 : Blocks →L[ℝ] ℝ) 0 hr ht (by norm_num) hp (x := x)
    (fun j i => by
      unfold x
      rw [Function.iterate_succ_apply', prox_groupLassoPenalty_apply hr ht]
      simp) hk
  have hz : ‖x 0‖ ^ 2 = 50 := by
    change ‖z‖ ^ 2 = 50
    rw [PiLp.norm_sq_eq_of_L2]
    norm_num [z, Fin.sum_univ_two, norm_v]
  have h0 : groupLassoObjective (0 : Blocks →L[ℝ] ℝ) 0 r 0 = 0 := by simp [groupLassoObjective]
  simpa only [h0, sub_zero, hz, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using h

#print axioms blockSoftThreshold
#print axioms blockSoftThreshold_real
#print axioms fenchelConjugate_mul_norm
#print axioms mem_convexSubdiff_mul_norm_iff
#print axioms prox_mul_norm
#print axioms groupLassoPenalty
#print axioms groupLassoPenalty_apply
#print axioms isProperFunction_groupLassoPenalty
#print axioms lowerSemicontinuous_groupLassoPenalty
#print axioms convex_realEpigraph_groupLassoPenalty
#print axioms mem_convexSubdiff_groupLassoPenalty_iff
#print axioms fenchelConjugate_groupLassoPenalty
#print axioms prox_groupLassoPenalty_apply
#print axioms groupLassoObjective
#print axioms exists_groupLasso_minimizer
#print axioms groupLasso_gap_le
#print axioms singleton_groups
#print axioms empty_groups
#print axioms zero_and_threshold
#print axioms mixed_blocks
#print axioms not_coordinatewise
#print axioms dual_ball_and_alignment
#print axioms zero_design_rate

end Optimlib.Examples.GroupLasso
