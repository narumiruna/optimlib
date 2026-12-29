import Optimlib

set_option autoImplicit false

open Set Filter Topology

namespace Optimlib.Examples.SubdiffSup

noncomputable def branch (n : ℕ) (x : ℝ) := x - 1 / ((n : ℝ) + 1)

private theorem branch_lt (n : ℕ) (x : ℝ) : branch n x < x :=
  sub_lt_self _ (by positivity)

private theorem bounded (x : ℝ) : BddAbove (range fun i => branch i x) :=
  ⟨x, forall_mem_range.mpr fun i => (branch_lt i x).le⟩

theorem supremum (x : ℝ) : (⨆ i, branch i x) = x := by
  refine le_antisymm (ciSup_le fun i => (branch_lt i x).le) ?_
  have h : Tendsto (fun i => branch i x) atTop (𝓝 x) := by
    simpa only [branch, sub_zero] using
      (tendsto_const_nhds (x := x)).sub tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto h (Eventually.of_forall fun i => le_ciSup (bounded x) i)

theorem no_active_branch (x : ℝ) : ¬ ∃ i, branch i x = ⨆ j, branch j x := by
  rw [supremum]
  exact fun ⟨i, hi⟩ => (branch_lt i x).ne hi

theorem near_active_hull (x : ℝ) :
    let S := ⋂ ε : ℝ, ⋂ _ : 0 < ε, closedConvexHull ℝ
      (⋃ i, ⋃ _ : (⨆ j, branch j x) - ε ≤ branch i x,
        epsilonSubdiff (fun y => ↑(branch i y)) x ε)
    convexSubdiff (fun y => ↑(⨆ i, branch i y)) x = S ∧ S = {1} := by
  have hc (n : ℕ) : ConvexOn ℝ univ (branch n) := by
    unfold branch
    simp only [sub_eq_add_neg]
    exact (convexOn_id convex_univ).add_const _
  intro S
  have h := convexSubdiff_iSup hc bounded x
  refine ⟨h, h.symm.trans ?_⟩
  ext u
  rw [mem_convexSubdiff_coe_iff, mem_singleton_iff]
  simp only [supremum, Real.inner_apply]
  constructor
  · intro hu
    linarith [hu (x + 1), hu (x - 1)]
  · rintro rfl y
    linarith

theorem unbounded_family_failure :
    let f (i x : ℝ) := x + i
    (∀ i, ConvexOn ℝ univ (f i)) ∧ (∀ y, ¬ BddAbove (range fun i => f i y)) ∧
    convexSubdiff (fun y => ↑(⨆ i, f i y)) 0 ≠
      ⋂ ε : ℝ, ⋂ _ : 0 < ε, closedConvexHull ℝ
        (⋃ i, ⋃ _ : (⨆ j, f j 0) - ε ≤ f i 0, epsilonSubdiff (fun y => ↑(f i y)) 0 ε) := by
  intro f
  have hb (y : ℝ) : ¬ BddAbove (range fun i => f i y) := by
    rintro ⟨b, hb⟩
    have h : y + (b - y + 1) ≤ b := hb (mem_range_self (b - y + 1))
    linarith
  have hs (y : ℝ) : (⨆ i, f i y) = 0 := Real.iSup_of_not_bddAbove (hb y)
  refine ⟨fun i => (convexOn_id convex_univ).add_const i, hb, fun he => ?_⟩
  have h : 1 ∈ convexSubdiff (fun y => ↑(⨆ i, f i y)) 0 := by
    rw [he]
    refine mem_iInter₂.mpr fun ε hε => subset_closedConvexHull (mem_iUnion₂.mpr
      ⟨0, ?_, mem_epsilonSubdiff_coe_iff.mpr fun y => ?_⟩)
    · simp [f, hε.le]
    · simp [f, hε.le]
  have hh := mem_convexSubdiff_coe_iff.mp h 1
  norm_num [hs, Real.inner_apply] at hh

#print axioms Optimlib.convexSubdiff_iSup
#print axioms supremum
#print axioms no_active_branch
#print axioms near_active_hull
#print axioms unbounded_family_failure

end Optimlib.Examples.SubdiffSup
