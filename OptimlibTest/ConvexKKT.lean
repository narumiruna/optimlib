/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples

open NLP

/-- Without objective convexity a stationary point can fail to minimize. -/
theorem neg_sq_kkt_not_minimizer :
    let f := fun x : ℝ => -(x ^ 2)
    let g := fun _ : Empty => fun _ : ℝ => (0 : ℝ)
    KKT f g g 0 0 0 ∧ 0 ∉ minimizers f (feasibleSet g g) := by
  intro f g
  have hd : HasGradientAt f 0 0 := by
    simpa [f] using (hasDerivAt_pow 2 (0 : ℝ)).fun_neg.hasGradientAt'
  refine ⟨⟨by simp [feasibleSet], by simp, by simp, by simp [hd.gradient]⟩, ?_⟩
  intro h
  have hle : f 0 ≤ f 1 := h.2 (by simp [feasibleSet])
  norm_num [f] at hle

/-- The active inequality has multiplier 2 at the global minimum. -/
theorem sq_one_sub_kkt_minimizer :
    let f := fun x : ℝ => x ^ 2
    let g := fun _ : Unit => fun x : ℝ => 1 - x
    let h := fun _ : Empty => fun _ : ℝ => (0 : ℝ)
    KKT f g h 1 (fun _ => 2) 0 ∧ 1 ∈ minimizers f (feasibleSet g h) := by
  intro f g h
  have df : HasGradientAt f 2 1 := by
    simpa [f] using (hasDerivAt_pow 2 (1 : ℝ)).hasGradientAt'
  have dg : HasGradientAt (g ()) (-1) 1 :=
    ((hasDerivAt_id' (1 : ℝ)).const_sub 1).hasGradientAt'
  have hk : KKT f g h 1 (fun _ => 2) 0 := by
    refine ⟨by simp [feasibleSet, g], by norm_num, by simp [g], ?_⟩
    norm_num [df.gradient, dg.gradient]
  refine ⟨hk, hk.mem_minimizers (Even.convexOn_pow even_two) (fun _ => ?_)
    (fun j => j.elim) df.differentiableAt (fun _ => dg.differentiableAt)⟩
  exact (convexOn_const 1 convex_univ).sub (concaveOn_id convex_univ)

/-- The functional constraint and the closed ray have exactly the same solutions. -/
theorem sq_one_sub_minimizers_eq_Ici :
    minimizers (fun x : ℝ => x ^ 2)
      (feasibleSet (fun _ : Unit => fun x : ℝ => 1 - x) (fun _ : Empty => fun _ => 0)) =
      minimizers (fun x : ℝ => x ^ 2) (Ici 1) := by
  exact minimizers_feasibleSet_eq fun y => by simp

/-- Two copies of the same equality do not obstruct Slater necessity. -/
theorem slater_kkt_repeated_equality :
    let g := fun _ : Unit => fun _ : ℝ => (-1 : ℝ)
    let h := fun _ : Bool => (id : ℝ → ℝ)
    ∃ μ ν, KKT id g h 0 μ ν := by
  intro g h
  refine (mem_minimizers_iff_exists_kkt_of_slater (convexOn_id convex_univ)
    (fun _ => convexOn_const _ convex_univ)
    (fun _ => affine_eq_add_inner_gradient (ContinuousAffineMap.id ℝ ℝ) 0)
    differentiableAt_id (fun _ => differentiableAt_const _) ⟨0, by simp, by simp⟩).mp ?_
  rw [mem_minimizers_feasibleSet_iff]
  simp

end Optimlib.Examples

#print axioms Optimlib.NLP.mem_minimizers_feasibleSet_iff
#print axioms Optimlib.NLP.minimizers_feasibleSet_eq
#print axioms Optimlib.NLP.affine_eq_add_inner_gradient
#print axioms Optimlib.NLP.KKT.mem_minimizers
#print axioms Optimlib.NLP.exists_kkt_of_slater
#print axioms Optimlib.NLP.mem_minimizers_iff_exists_kkt_of_slater
#print axioms Optimlib.Examples.neg_sq_kkt_not_minimizer
#print axioms Optimlib.Examples.sq_one_sub_kkt_minimizer
#print axioms Optimlib.Examples.sq_one_sub_minimizers_eq_Ici
#print axioms Optimlib.Examples.slater_kkt_repeated_equality
