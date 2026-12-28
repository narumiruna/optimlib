/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Filter Topology

namespace Optimlib.Examples

open NLP

/-- The sufficient condition applies to every positive definite quadratic form. -/
theorem posDef_quadratic_growth {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] (Q : QuadraticForm ℝ X) (hQ : Q.PosDef) :
    HasQuadraticGrowthOn Q Set.univ 0 ∧ IsStrictLocalMinOn Q Set.univ 0 := by
  let g : Empty → X → ℝ := 0
  have hk : KKT Q g g 0 0 0 := by
    refine ⟨⟨fun i => i.elim, fun j => j.elim⟩, fun i => i.elim, fun i => i.elim, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    apply (InnerProductSpace.toDual ℝ X).injective
    rw [toDual_gradient, fderiv_quadraticMap, map_zero, map_zero]
  have hpos : ∀ d ∈ criticalCone Q g g 0, d ≠ 0 → 0 < lagrangianHessian Q g g 0 0 0 d := by
    intro d _ hd
    have he : NLP.lagrangian Q g g 0 0 = Q := by ext; simp [NLP.lagrangian]
    rw [lagrangianHessian, he, directionalSecond_quadraticMap, smul_eq_mul]
    exact mul_pos two_pos (hQ d hd)
  have hf : ContDiffAt ℝ 2 Q 0 := (contDiff_quadraticMap Q).contDiffAt
  have hg : ∀ i, ContDiffAt ℝ 2 (g i) 0 := fun i => i.elim
  simpa [feasibleSet] using And.intro (hk.hasQuadraticGrowthOn hf hg hg hpos)
    (hk.isStrictLocalMinOn hf hg hg hpos)

/-- Even at a smooth KKT point, a positive semidefinite Hessian need not give a minimum. -/
theorem cubic_psd_not_localMin :
    let f := fun x : ℝ => x ^ 3
    let g : Empty → ℝ → ℝ := 0
    ContDiffAt ℝ 2 f 0 ∧ KKT f g g 0 0 0 ∧ (∀ d, 0 ≤ lagrangianHessian f g g 0 0 0 d) ∧
      ¬ IsLocalMinOn f (feasibleSet g g) 0 := by
  intro f g
  have hf : ContDiffAt ℝ 2 f 0 := contDiffAt_id.pow 3
  refine ⟨hf, ?_, ?_, ?_⟩
  · refine ⟨⟨fun i => i.elim, fun j => j.elim⟩, fun i => i.elim, fun i => i.elim, ?_⟩
    norm_num [f, gradient_eq_deriv', (hasDerivAt_pow 3 (0 : ℝ)).deriv]
  · intro d
    have he : NLP.lagrangian f g g 0 0 = f := by ext; simp [NLP.lagrangian]
    rw [lagrangianHessian, he, ← iteratedDeriv_two_line hf d, iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fun t : ℝ => (t * d) ^ 3) = fun t => 3 * t ^ 2 * d ^ 3 := by
      funext t
      norm_num [mul_pow, ((hasDerivAt_pow 3 t).mul_const (d ^ 3)).deriv]
    simp only [f, smul_eq_mul, zero_add, hd]
    norm_num [(((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).mul_const (d ^ 3)).deriv]
  · intro hm
    have hmin : ∀ᶠ y in 𝓝 (0 : ℝ), 0 ≤ y ^ 3 := by
      simpa [IsLocalMinOn, IsMinFilter, feasibleSet, f] using hm
    obtain ⟨y, hy, hyneg⟩ := ((hmin.filter_mono (nhdsWithin_le_nhds (s := Set.Iio 0))).and
      eventually_mem_nhdsWithin).exists
    exact ((show Odd 3 by decide).pow_neg (show y < 0 from hyneg)).not_ge hy

/-- The quartic has a strict minimum, but its ratio to the squared distance tends to zero. -/
theorem quartic_strict_not_quadratic_growth :
    IsStrictLocalMinOn (fun x : ℝ => x ^ 4) Set.univ 0 ∧
      ¬ HasQuadraticGrowthOn (fun x : ℝ => x ^ 4) Set.univ 0 := by
  refine ⟨⟨Set.mem_univ _, .of_forall fun y hy => ?_⟩, ?_⟩
  · simpa using (show Even 4 by decide).pow_pos hy
  · rintro ⟨_, c, hc, hg⟩
    simp [Real.norm_eq_abs] at hg
    have hs : ∀ᶠ y in 𝓝 (0 : ℝ), y ^ 2 < c := by
      exact (continuousAt_id.pow 2).eventually_lt continuousAt_const (by simpa using hc)
    obtain ⟨y, ⟨hy, hyc⟩, hypos⟩ := (((hg.and hs).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).and eventually_mem_nhdsWithin).exists
    exact (mul_lt_mul_of_pos_right hyc (sq_pos_of_pos (show 0 < y from hypos))).not_ge
      (by simpa [← pow_add] using hy)

end Optimlib.Examples

#print axioms Optimlib.HasQuadraticGrowthOn
#print axioms Optimlib.IsStrictLocalMinOn
#print axioms Optimlib.HasQuadraticGrowthOn.isStrictLocalMinOn
#print axioms Optimlib.IsStrictLocalMinOn.isLocalMinOn
#print axioms Optimlib.tendsto_second_quotient
#print axioms Optimlib.NLP.KKT.hasQuadraticGrowthOn
#print axioms Optimlib.NLP.KKT.isStrictLocalMinOn
#print axioms Optimlib.Examples.posDef_quadratic_growth
#print axioms Optimlib.Examples.cubic_psd_not_localMin
#print axioms Optimlib.Examples.quartic_strict_not_quadratic_growth
