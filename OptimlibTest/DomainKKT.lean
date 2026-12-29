/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.DomainKKT

private abbrev noRows : ℝ →L[ℝ] EuclideanSpace ℝ Empty := 0

private def noFunctions : Empty → ℝ → ℝ := Empty.elim

/-- The positive ray contributes the nonzero outward normal `-1`. -/
theorem ray_needs_normal :
    Mixed.KKT (Ici 0) id noFunctions noRows 0 noRows 0 0 0 0 0 ∧
      -(gradient (id : ℝ → ℝ) 0) ∈ regularNormalConeAt (Ici 0) 0 ∧
      gradient (id : ℝ → ℝ) 0 ≠ 0 := by
  have hm : IsMinOn id (Ici (0 : ℝ)) 0 := fun _ hy => hy
  have hn := (isMinOn_iff_neg_gradient_mem_regularNormalConeAt
    (convexOn_id (convex_Ici _)) (by simp) differentiableAt_id).mp hm
  refine ⟨⟨by simp [Mixed.feasibleSet, Mixed.polyhedron, noRows], le_rfl, le_rfl,
    by simp, by simp, ?_⟩, hn, ?_⟩
  · simp [isMinOn_iff, Mixed.lagrangian]
  · simp [(hasDerivAt_id (0 : ℝ)).hasGradientAt'.gradient]

/-- Minimize `x` subject to `x² ≤ 1`, `x ≤ 0` and `x = 0`. The affine
inequality cannot be strict. The equality multiplier may be negative. -/
theorem mixed_rows_nlp :
    let g := fun _ : Unit => fun x : ℝ => x ^ 2 - 1
    let A := (ContinuousLinearMap.id ℝ ℝ).smulRight
      (WithLp.toLp 2 (fun _ : Unit => (1 : ℝ)))
    let μ : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => 2
    let ν : EuclideanSpace ℝ Unit := WithLp.toLp 2 fun _ => -3
    Mixed.KKT univ id g A 0 A 0 0 0 μ ν ∧
      ∃ l m n, NLP.KKT id (Sum.elim g (fun _ : Unit => id)) (fun _ : Unit => id) 0
        (Sum.elim l m) n := by
  intro g A μ ν
  have hg (i : Unit) : ConvexOn ℝ univ (g i) :=
    (Even.convexOn_pow even_two).sub (concaveOn_const _ convex_univ)
  have dg (i : Unit) : HasGradientAt (g i) 0 0 := by
    simpa [g] using ((hasDerivAt_pow 2 (0 : ℝ)).sub_const 1).hasGradientAt'
  have hrow : (fun i y => A y i - (0 : EuclideanSpace ℝ Unit) i) = (fun _ : Unit => id) := by
    funext i y
    simp [A]
  have he := Mixed.kkt_univ_iff_nlp (B := A) (d := 0) (A := A) (b := 0)
    (convexOn_id convex_univ) hg differentiableAt_id (fun i => (dg i).differentiableAt)
    (l := 0) (μ := μ) (ν := ν)
  rw [hrow] at he
  have hk := he.mpr (by
    refine ⟨by simp [NLP.feasibleSet, Sum.forall, g], by simp [Sum.forall, μ],
      by simp [Sum.forall], ?_⟩
    norm_num [Fintype.sum_sum_type, μ, ν, (hasDerivAt_id (0 : ℝ)).hasGradientAt'.gradient])
  obtain ⟨l, m, n, h⟩ := Mixed.exists_kkt (convexOn_id convex_univ) hg
    ⟨0, interior_subset_intrinsicInterior (by simp), by simp [Mixed.polyhedron], by simp [g]⟩
    hk.mem_minimizers
  have h' := (Mixed.kkt_univ_iff_nlp (convexOn_id convex_univ) hg differentiableAt_id
    (fun i => (dg i).differentiableAt)).mp h
  rw [hrow] at h'
  exact ⟨hk, l.ofLp, m.ofLp, n.ofLp, h'⟩

/-- A convex nonlinear row with zero derivative can isolate the minimizer
without admitting any multiplier. -/
theorem square_no_multiplier :
    let g := fun _ : Unit => fun x : ℝ => x ^ 2
    0 ∈ minimizers id (Mixed.feasibleSet univ g noRows 0 noRows 0) ∧
      (¬ ∃ z, ∀ i, g i z < 0) ∧
      ¬ ∃ l μ ν, Mixed.KKT univ id g noRows 0 noRows 0 0 l μ ν := by
  intro g
  refine ⟨⟨by simp [Mixed.feasibleSet, Mixed.polyhedron, g, noRows], fun y hy => ?_⟩, ?_, ?_⟩
  · have h : y ^ 2 ≤ 0 := hy.2.2 ()
    change 0 ≤ y
    nlinarith
  · exact fun ⟨z, hz⟩ => (sq_nonneg z).not_gt (hz ())
  · rintro ⟨l, μ, ν, hk⟩
    have dg (i : Unit) : HasGradientAt (g i) 0 0 := by
      simpa [g] using (hasDerivAt_pow 2 (0 : ℝ)).hasGradientAt'
    have h := (Mixed.kkt_univ_iff_nlp (convexOn_id convex_univ)
      (fun _ => Even.convexOn_pow even_two) differentiableAt_id
      (fun i => (dg i).differentiableAt)).mp hk
    have h0 : gradient (fun x : ℝ => x ^ 2) 0 = 0 := (dg ()).gradient
    have hs := h.stationarity
    norm_num [Fintype.sum_sum_type, (hasDerivAt_id (0 : ℝ)).hasGradientAt'.gradient,
      h0] at hs

end Optimlib.Examples.DomainKKT

#print axioms Optimlib.Mixed.KKT
#print axioms Optimlib.isMinOn_iff_neg_gradient_mem_regularNormalConeAt
#print axioms Optimlib.isMinOn_iff_gradient_eq_zero_of_mem_interior
#print axioms Optimlib.Mixed.KKT.mem_minimizers
#print axioms Optimlib.Mixed.exists_kkt
#print axioms Optimlib.Mixed.convexOn_lagrangian
#print axioms Optimlib.Mixed.hasGradientAt_lagrangian
#print axioms Optimlib.Mixed.kkt_univ_iff_nlp
#print axioms Optimlib.Examples.DomainKKT.ray_needs_normal
#print axioms Optimlib.Examples.DomainKKT.mixed_rows_nlp
#print axioms Optimlib.Examples.DomainKKT.square_no_multiplier
