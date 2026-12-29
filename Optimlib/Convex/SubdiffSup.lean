module

public import Mathlib.Analysis.Convex.Topology
public import Optimlib.Convex.EpsilonSubdiff
public import Optimlib.Convex.SubdiffBasic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {ι H : Type*} [Nonempty ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [FiniteDimensional ℝ H] {f : ι → H → ℝ}

private theorem exists_near_active_slope (hc : ∀ i, ConvexOn ℝ univ (f i))
    (hb : ∀ y, BddAbove (range fun i => f i y)) {x u : H}
    (hu : u ∈ convexSubdiff (fun y => ↑(⨆ i, f i y)) x)
    {ε b : ℝ} (hε : 0 < ε) {d : H} (hd : b < ⟪u, d⟫) :
    ∃ i, (⨆ j, f j x) - ε ≤ f i x ∧
      ∃ v ∈ epsilonSubdiff (fun y => ↑(f i y)) x ε, b < ⟪v, d⟫ := by
  let F (y : H) := ⨆ i, f i y
  have hF (i : ι) (y : H) : f i y ≤ F y := le_ciSup (hb y) i
  obtain ⟨t, ht, hsmall⟩ := exists_pos_mul_lt hε (max ε (F (x + d) - F x + ε - b))
  rw [mul_comm] at hsmall
  have ht₁ : t < 1 := by
    have h := (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.le).trans_lt hsmall
    exact lt_of_mul_lt_mul_right (by simpa using h : t * ε < 1 * ε) hε.le
  have hgap := (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.le).trans_lt hsmall
  have hz : F x + t * b < F (x + t • d) := by
    have h := mem_convexSubdiff_coe_iff.mp hu (x + t • d)
    rw [add_sub_cancel_left, real_inner_smul_right] at h
    exact (add_lt_add_right (mul_lt_mul_of_pos_left hd ht) _).trans_le h
  obtain ⟨i, hi⟩ := exists_lt_of_lt_ciSup hz
  obtain ⟨v, hv⟩ := convexSubdiff_coe_nonempty (hc i) (x + t • d)
  have hs (y : H) : f i (x + t • d) - t * ⟪v, d⟫ + ⟪v, y - x⟫ ≤ f i y := by
    have h := mem_convexSubdiff_coe_iff.mp hv y
    rw [← sub_sub, inner_sub_right, real_inner_smul_right] at h
    linarith only [h]
  have hx := hs x
  rw [sub_self, inner_zero_right, add_zero] at hx
  have hy := (hs (x + d)).trans (hF i _)
  rw [add_sub_cancel_left] at hy
  have ha : F x - ε ≤ f i (x + t • d) - t * ⟪v, d⟫ := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr ht₁)
    linarith only [hi, hgap, mul_le_mul_of_nonneg_left hy ht.le]
  refine ⟨i, ha.trans hx, v, mem_epsilonSubdiff_coe_iff.mpr (fun y => ?_), ?_⟩
  · linarith only [ha, hF i x, hs y]
  · apply lt_of_mul_lt_mul_left _ ht.le
    linarith only [hi, hx, hF i x]

theorem convexSubdiff_iSup (hc : ∀ i, ConvexOn ℝ univ (f i))
    (hb : ∀ y, BddAbove (range fun i => f i y)) (x : H) :
    convexSubdiff (fun y => ↑(⨆ i, f i y)) x =
      ⋂ ε : ℝ, ⋂ _ : 0 < ε, closedConvexHull ℝ
        (⋃ i, ⋃ _ : (⨆ j, f j x) - ε ≤ f i x, epsilonSubdiff (fun y => ↑(f i y)) x ε) := by
  refine Subset.antisymm (fun u hu => mem_iInter₂.mpr fun ε hε => ?_) ?_
  · by_contra hout
    obtain ⟨L, b, hL, hb'⟩ := geometric_hahn_banach_closed_point convex_closedConvexHull
      isClosed_closedConvexHull hout
    let d := (InnerProductSpace.toDual ℝ H).symm L
    have he (v : H) : ⟪v, d⟫ = L v := by
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    obtain ⟨i, hi, v, hv, hgt⟩ := exists_near_active_slope hc hb hu hε (hb'.trans_eq (he u).symm)
    exact (hL v (subset_closedConvexHull (mem_iUnion₂.mpr ⟨i, hi, hv⟩))).not_ge
      (hgt.trans_eq (he v)).le
  · rw [← iInter_epsilonSubdiff_pos]
    refine subset_iInter fun ε => subset_iInter fun hε => ?_
    refine (iInter₂_subset (ε / 2) (half_pos hε)).trans
      (closedConvexHull_min ?_ (convex_epsilonSubdiff _ _ _) (isClosed_epsilonSubdiff _ _ _))
    refine iUnion₂_subset fun i hi v hv => mem_epsilonSubdiff_coe_iff.mpr fun y => ?_
    have hy : f i y ≤ ⨆ j, f j y := le_ciSup (hb y) i
    linarith only [hi, mem_epsilonSubdiff_coe_iff.mp hv y, hy]

end Optimlib
