import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.SubdiffMax

private theorem pos_convex : ConvexOn ℝ univ (fun x : ℝ => x) := convexOn_id convex_univ

private theorem neg_convex : ConvexOn ℝ univ (fun x : ℝ => -x) := (concaveOn_id convex_univ).neg

private theorem kink_convex : ConvexOn ℝ univ (fun x : ℝ => max x (-x)) :=
  pos_convex.sup neg_convex

theorem triple_tie :
    convexSubdiff (fun x : ℝ => ↑(max (max x (-x)) (-1))) 0 = Icc (-1) 1 := by
  rw [convexSubdiff_max kink_convex (convexOn_const _ convex_univ),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num),
    convexSubdiff_max pos_convex neg_convex, ite_eq_right (by norm_num),
    ite_eq_right (by norm_num),
    (hasGradientAt_iff_convexSubdiff_coe_eq_singleton pos_convex).mp (hasDerivAt_id' 0).hasGradientAt',
    (hasGradientAt_iff_convexSubdiff_coe_eq_singleton neg_convex).mp
      (hasDerivAt_id' 0).neg.hasGradientAt', union_comm, singleton_union,
    convexHull_pair, segment_eq_Icc (by norm_num)]

theorem triple_unique :
    convexSubdiff (fun x : ℝ => ↑(max (max x (-x)) (-1))) 1 = {1} := by
  rw [convexSubdiff_max kink_convex (convexOn_const _ convex_univ),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num), convexSubdiff_max pos_convex neg_convex,
    ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
  exact (hasGradientAt_iff_convexSubdiff_coe_eq_singleton pos_convex).mp
    (hasDerivAt_id' 1).hasGradientAt'

theorem nonsmooth_active :
    convexSubdiff (fun x : ℝ => ↑(max (max x (-x)) 0)) 0 = Icc (-1) 1 := by
  have he := triple_tie
  rw [convexSubdiff_max kink_convex (convexOn_const _ convex_univ),
    ite_eq_right (by norm_num), ite_eq_left (by norm_num)] at he
  rw [convexSubdiff_max kink_convex (convexOn_const _ convex_univ),
    ite_eq_right (by norm_num), ite_eq_right (by norm_num), he,
    (hasGradientAt_iff_convexSubdiff_coe_eq_singleton (convexOn_const _ convex_univ)).mp
      (hasGradientAt_const 0 0), union_eq_self_of_subset_right (singleton_subset_iff.mpr (by norm_num)),
    (convex_Icc _ _).convexHull_eq]

theorem finite_and_approximate {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [Finite ι] [Nonempty ι] {f : ι → H → ℝ}
    (hc : ∀ i, ConvexOn ℝ univ (f i)) (x : H) :
    convexHull ℝ (⋃ i, ⋃ _ : f i x = ⨆ j, f j x, convexSubdiff (fun y => ↑(f i y)) x) =
      ⋂ ε : ℝ, ⋂ _ : 0 < ε, closedConvexHull ℝ
        (⋃ i, ⋃ _ : (⨆ j, f j x) - ε ≤ f i x, epsilonSubdiff (fun y => ↑(f i y)) x ε) :=
  (convexSubdiff_finite_iSup hc x).symm.trans (convexSubdiff_iSup hc
    (fun _ => Finite.bddAbove_range _) x)

end Optimlib.Examples.SubdiffMax

#print axioms Optimlib.mem_convexHull_iff_finrank
#print axioms Optimlib.isCompact_convexHull
#print axioms Optimlib.convexOn_ciSup_of_bddAbove
#print axioms Optimlib.convexSubdiff_subset_of_le_of_eq
#print axioms Optimlib.exists_active_convexDirectionalDeriv_eq
#print axioms Optimlib.convexDirectionalDeriv_finite_iSup
#print axioms Optimlib.convexSubdiff_finite_iSup
#print axioms Optimlib.convexSubdiff_max
#print axioms Optimlib.Examples.SubdiffMax.triple_tie
#print axioms Optimlib.Examples.SubdiffMax.triple_unique
#print axioms Optimlib.Examples.SubdiffMax.nonsmooth_active
#print axioms Optimlib.Examples.SubdiffMax.finite_and_approximate
