import Optimlib

set_option autoImplicit false

open Optimlib.FrankWolfe
open scoped Pointwise RealInnerProductSpace

namespace Optimlib.Examples.FrankWolfeGeometry

noncomputable def axes (i : Fin 2) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single i 1

theorem barycenter_axes (a : Fin 2 → ℝ) : barycenter axes a = WithLp.toLp 2 a := by
  ext i
  fin_cases i <;> simp [barycenter, axes]

theorem simplex_hoffman_2d :
    ∃ K : ℝ, 0 < K ∧ ∀ a b : Fin 2 → ℝ, IsWeights a → IsWeights b →
      ∑ i, |a i - b i| ≤ K * ‖WithLp.toLp 2 a - WithLp.toLp 2 b‖ := by
  obtain ⟨K, hK, h⟩ := exists_weight_correction axes
  refine ⟨K, hK, fun a b ha hb => ?_⟩
  obtain ⟨c, _, he, hle⟩ := h _ (hb.barycenter_mem axes) a ha
  rw [barycenter_axes, barycenter_axes, (WithLp.toLp_injective 2).eq_iff] at he
  simpa only [he, barycenter_axes] using hle

local notation "Space" => EuclideanSpace ℝ (Fin 3)

noncomputable def diamond : Fin 4 → Space :=
  ![!₂[1, 0, 0], !₂[-1, 0, 0], !₂[0, 1, 0], !₂[0, -1, 0]]

local notation "D" => convexHull ℝ (Set.range diamond)

theorem embedded_polytope :
    IsPolyhedralSet D ∧ Bornology.IsBounded D ∧ ∀ x ∈ D, x 2 = 0 := by
  have hf := Set.finite_range diamond
  refine ⟨?_, (hf.isCompact_convexHull ℝ).isBounded, fun x hx => ?_⟩
  · have hz : (PointedCone.hull ℝ ({0} : Set Space) : Set Space) = 0 := by
      ext x
      rw [SetLike.mem_coe, PointedCone.mem_hull_singleton, Set.mem_zero]
      simp [eq_comm]
      exact fun _ => ⟨0, le_rfl⟩
    have h := IsPolyhedralSet.convexHull_add_pointedCone_hull hf (Set.finite_singleton (0 : Space))
    rwa [hz, add_zero] at h
  · obtain ⟨a, _, rfl⟩ := mem_convexHull_iff_exists_weights.mp hx
    simp [barycenter, Fin.sum_univ_four, diamond]

noncomputable def horizontal : Fin 4 → ℝ := ![1 / 2, 1 / 2, 0, 0]

noncomputable def vertical : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]

theorem two_representations :
    IsWeights horizontal ∧ IsWeights vertical ∧ horizontal ≠ vertical ∧
      barycenter diamond horizontal = 0 ∧ barycenter diamond vertical = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [IsWeights, horizontal, Fin.forall_fin_succ, Fin.sum_univ_four]
  · norm_num [IsWeights, vertical, Fin.forall_fin_succ, Fin.sum_univ_four]
  · intro he
    have h := congrFun he 0
    norm_num [horizontal, vertical] at h
  · ext i
    fin_cases i <;> norm_num [barycenter, diamond, horizontal, Fin.sum_univ_four]
  · ext i
    fin_cases i <;> norm_num [barycenter, diamond, vertical, Fin.sum_univ_four]

theorem arbitrary_representation_fails :
    ¬ ∃ K : ℝ, ∀ a b, IsWeights a → IsWeights b →
      ∑ i, |a i - b i| ≤ K * ‖barycenter diamond a - barycenter diamond b‖ := by
  rintro ⟨K, h⟩
  obtain ⟨ha, hb, _, hea, heb⟩ := two_representations
  have hh := h _ _ ha hb
  rw [hea, heb] at hh
  norm_num [Fin.sum_univ_four, horizontal, vertical] at hh

theorem diamond_quadratic :
    LipschitzWith 1 (gradient (halfSquaredDist (0 : Space))) ∧
      StrongConvexOn D 1 (halfSquaredDist 0) ∧ (0 : Space) ∈ minimizers (halfSquaredDist 0) D := by
  have hg : gradient (halfSquaredDist (0 : Space)) = id := by
    funext x
    rw [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero, id_eq]
  refine ⟨by rw [hg]; exact LipschitzWith.id, ?_, ?_⟩
  · rw [strongConvexOn_iff_convex]
    simpa [halfSquaredDist, div_eq_inv_mul] using
      convexOn_const (0 : ℝ) (convex_convexHull ℝ (Set.range diamond))
  · rw [mem_minimizers_halfSquaredDist_iff (convex_convexHull ℝ _)]
    exact ⟨mem_convexHull_iff_exists_weights.mpr
      ⟨horizontal, two_representations.1, two_representations.2.2.2.1⟩, by simp⟩

theorem embedded_geometric_bound :
    ∃ μA : ℝ, 0 < μA ∧ μA ≤ 4 ∧ ∀ a, IsWeights a → ∀ s v,
      IsFWAtom diamond (barycenter diamond a) s →
      IsAwayAtom diamond a (barycenter diamond a) v →
      2 * μA * halfSquaredDist 0 (barycenter diamond a) ≤
        ⟪barycenter diamond a, diamond v - diamond s⟫ ^ 2 := by
  obtain ⟨_, hsc, hmin⟩ := diamond_quadratic
  obtain ⟨μA, hμA, h⟩ := exists_geometric_bound diamond zero_lt_one hsc
    (fun x _ => (hasGradientAt_halfSquaredDist _ x).differentiableAt)
  have bound (a : Fin 4 → ℝ) (ha : IsWeights a) (s v : Fin 4) := h 0 hmin.1 a ha s v
  simp only [(hasGradientAt_halfSquaredDist _ _).gradient, sub_zero,
    show halfSquaredDist (0 : Space) 0 = 0 by simp [halfSquaredDist]] at bound
  refine ⟨μA, hμA, ?_, bound⟩
  let a : Fin 4 → ℝ := ![1, 0, 0, 0]
  have ha : IsWeights a := by norm_num [IsWeights, a, Fin.forall_fin_succ, Fin.sum_univ_four]
  have he : barycenter diamond a = diamond 0 := by simp [barycenter, a, Fin.sum_univ_four]
  have hvertex := bound a ha 1 0
  rw [he] at hvertex
  have hs : IsFWAtom diamond (diamond 0) 1 := by
    norm_num [IsFWAtom, diamond, Fin.forall_fin_succ, PiLp.inner_apply,
      Real.inner_apply, Fin.sum_univ_three]
  have hv : IsAwayAtom diamond a (diamond 0) 0 := by
    norm_num [IsAwayAtom, a, Fin.forall_fin_succ]
  have hvtx := hvertex hs hv
  norm_num [halfSquaredDist, diamond, EuclideanSpace.real_norm_sq_eq,
    PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three] at hvtx
  linarith only [hvtx]

end Optimlib.Examples.FrankWolfeGeometry

#print axioms Optimlib.FrankWolfe.twice_inner_sub_barycenter_le
#print axioms Optimlib.FrankWolfe.exists_weight_correction
#print axioms Optimlib.FrankWolfe.geometric_bound_of_weight_correction
#print axioms Optimlib.FrankWolfe.exists_geometric_bound
#print axioms Optimlib.Examples.FrankWolfeGeometry.axes
#print axioms Optimlib.Examples.FrankWolfeGeometry.barycenter_axes
#print axioms Optimlib.Examples.FrankWolfeGeometry.simplex_hoffman_2d
#print axioms Optimlib.Examples.FrankWolfeGeometry.diamond
#print axioms Optimlib.Examples.FrankWolfeGeometry.embedded_polytope
#print axioms Optimlib.Examples.FrankWolfeGeometry.horizontal
#print axioms Optimlib.Examples.FrankWolfeGeometry.vertical
#print axioms Optimlib.Examples.FrankWolfeGeometry.two_representations
#print axioms Optimlib.Examples.FrankWolfeGeometry.arbitrary_representation_fails
#print axioms Optimlib.Examples.FrankWolfeGeometry.diamond_quadratic
#print axioms Optimlib.Examples.FrankWolfeGeometry.embedded_geometric_bound
