import Optimlib

set_option autoImplicit false

open Set

namespace Optimlib.Examples.ConvexOperations

theorem indicator_scaling :
    let f := convexIndicator (Ici (0 : ℝ))
    effectiveDomain (fun x => ((2 : ℝ) : EReal) * f x) = Ici 0 ∧
      effectiveDomain (fun x => ((0 : ℝ) : EReal) * f x) = univ := by
  intro f
  rw [effectiveDomain_const_mul (by norm_num : (0 : ℝ) < 2)]
  simp [f, effectiveDomain_convexIndicator, show effectiveDomain (fun _ : ℝ => (0 : EReal)) = univ by
    ext; simp [mem_effectiveDomain]]

theorem weighted_indicator :
    let w (i : Bool) : ℝ := if i then 2 else 0
    let F (i : Bool) := convexIndicator (if i then Ici (0 : ℝ) else Iic (-1))
    let g (x : ℝ) := ∑ i, (w i : EReal) * F i x
    Convex ℝ (realEpigraph g) ∧ effectiveDomain g = Ici 0 := by
  intro w F g
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by intro i _; cases i <;> norm_num [w]
  have hf : ∀ i ∈ Finset.univ, 0 < w i → ∀ x, F i x ≠ ⊥ := by
    intro i _ hi
    cases i
    · simp [w] at hi
    · exact (isProperFunction_convexIndicator_iff.mpr nonempty_Ici).ne_bot
  refine ⟨convex_realEpigraph_weightedSum hw hf ?_, (effectiveDomain_weightedSum hw hf).trans ?_⟩
  · intro i _ hi
    cases i
    · simp [w] at hi
    · exact convex_realEpigraph_convexIndicator (convex_Ici _)
  · ext; norm_num [F, w]

theorem bottom_breaks_weighted_domain :
    let F (i : Bool) (_ : ℝ) : EReal := if i then ⊤ else ⊥
    effectiveDomain (fun x => ∑ i, ((1 : ℝ) : EReal) * F i x) = univ ∧
      effectiveDomain (F true) = ∅ := by
  intro F
  constructor <;> ext <;> simp [mem_effectiveDomain, F]

theorem reflected_ray :
    let A : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap 1 0
    let g := convexIndicator (Ici (0 : ℝ)) ∘ A
    Convex ℝ (realEpigraph g) ∧ effectiveDomain g = Iic 1 := by
  intro A g
  refine ⟨convex_realEpigraph_comp_affineMap A (convex_realEpigraph_convexIndicator (convex_Ici _)), ?_⟩
  change A ⁻¹' effectiveDomain (convexIndicator (Ici (0 : ℝ))) = Iic 1
  rw [effectiveDomain_convexIndicator]
  ext x
  simp [A, AffineMap.lineMap_apply]

theorem monotone_double :
    Convex ℝ (realEpigraph ((fun t : EReal => t + t) ∘ (fun x : ℝ => (↑‖x‖ : EReal)))) := by
  refine convex_realEpigraph_comp_monotone (fun _ => EReal.coe_ne_bot _)
    (convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ))
    (fun _ _ h => add_le_add h h) (by simp) ?_
  simp only [← EReal.coe_add]
  exact convex_realEpigraph_coe_iff.mpr ((convexOn_id convex_univ).add (convexOn_id convex_univ))

theorem decreasing_outer_fails :
    let φ (t : EReal) := if t = ⊤ then ⊤ else -t
    let f (x : ℝ) : EReal := ↑‖x‖
    φ ⊤ = ⊤ ∧ Convex ℝ (realEpigraph (fun t : ℝ => φ t)) ∧ Convex ℝ (realEpigraph f) ∧
      ¬ Convex ℝ (realEpigraph (φ ∘ f)) := by
  intro φ f
  refine ⟨by simp [φ], ?_, convex_realEpigraph_coe_iff.mpr (convexOn_norm convex_univ), ?_⟩
  · simp only [φ, EReal.coe_ne_top, ite_false, ← EReal.coe_neg]
    exact convex_realEpigraph_coe_iff.mpr ((-LinearMap.id : ℝ →ₗ[ℝ] ℝ).convexOn convex_univ)
  · simp only [Function.comp_def, φ, f, EReal.coe_ne_top, ite_false, ← EReal.coe_neg,
      convex_realEpigraph_coe_iff]
    intro hc
    have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have := hc.2 (mem_univ (-1)) (mem_univ 1) hh hh (by norm_num)
    norm_num at this

theorem partial_perspective :
    Convex ℝ (realEpigraph (partialValue (perspective (norm : ℝ → ℝ)) (perspectiveDomain univ))) :=
  convex_realEpigraph_partialValue (convexOn_perspective (convexOn_norm convex_univ))

theorem supremum_of_convolutions :
    Convex ℝ (realEpigraph (fun x => ⨆ a : ℝ,
      infimalConvolution (convexIndicator (Ici a)) (convexIndicator (Ici (-a))) x)) :=
  convex_realEpigraph_iSup fun _ => convex_realEpigraph_infimalConvolution
    (isProperFunction_convexIndicator_iff.mpr nonempty_Ici)
    (isProperFunction_convexIndicator_iff.mpr nonempty_Ici)
    (convex_realEpigraph_convexIndicator (convex_Ici _))
    (convex_realEpigraph_convexIndicator (convex_Ici _))

end Optimlib.Examples.ConvexOperations

#print axioms Optimlib.effectiveDomain_const_mul
#print axioms Optimlib.effectiveDomain_weightedSum
#print axioms Optimlib.convex_realEpigraph_comp_affineMap
#print axioms Optimlib.convex_realEpigraph_comp_monotone
#print axioms Optimlib.convex_realEpigraph_const_mul
#print axioms Optimlib.convex_realEpigraph_add
#print axioms Optimlib.convex_realEpigraph_weightedSum
#print axioms Optimlib.Examples.ConvexOperations.indicator_scaling
#print axioms Optimlib.Examples.ConvexOperations.weighted_indicator
#print axioms Optimlib.Examples.ConvexOperations.bottom_breaks_weighted_domain
#print axioms Optimlib.Examples.ConvexOperations.reflected_ray
#print axioms Optimlib.Examples.ConvexOperations.monotone_double
#print axioms Optimlib.Examples.ConvexOperations.decreasing_outer_fails
#print axioms Optimlib.Examples.ConvexOperations.partial_perspective
#print axioms Optimlib.Examples.ConvexOperations.supremum_of_convolutions
