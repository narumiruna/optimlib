import Optimlib

set_option autoImplicit false

open Filter Set Topology

namespace Optimlib.Examples.KKTChainRule

theorem jointly_smooth :
    let f := fun r x : ℝ => (x - r) ^ 2
    let g := fun (r : ℝ) (_ : Unit) (x : ℝ) => r * x - 1
    let h := fun (r : ℝ) (_ : Unit) (x : ℝ) => x - r
    ContDiffAt ℝ 1 (NLP.parametricKKTResidual f g h) (1, 1, 0, 0) := by
  intro f g h
  apply NLP.contDiffAt_parametricKKTResidual
  · unfold f Function.uncurry
    fun_prop
  · intro i
    unfold g
    fun_prop
  · intro j
    unfold h
    fun_prop

theorem nonlinear_residual :
    ∃ T : ℝ → ℝ, T 0 = 0 ∧ HasHadamardDerivAt T 0 1 (-1) ∧
      ∃ V ∈ 𝓝 (0 : ℝ), ∀ᶠ y in 𝓝 0, ∀ z : ℝ,
        z ∈ V ∧ z + y + y * z = 0 ↔ z = T y := by
  let Δ : ℝ × ℝ → ℝ := fun p => p.1 + p.1 * p.2
  have hd : HasStrictFDerivAt Δ
      ((ContinuousLinearMap.id ℝ ℝ).comp (.fst ℝ ℝ ℝ)) (0, 0) := by
    have hf := hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0, 0) : ℝ × ℝ))
    apply (hf.fun_add (hf.mul hasStrictFDerivAt_snd)).congr_fderiv
    simp
  obtain ⟨R, hr, hR, _, V, hv, he⟩ := exists_parameterized_response
    (Q := fun r z : ℝ => z = r) (S := id) rfl
    (locallyLipschitzAt_of_lipschitzWith LipschitzWith.id _)
    ⟨univ, univ_mem, .of_forall fun _ _ => and_iff_right (mem_univ _)⟩ (by simp [Δ]) hd
  refine ⟨R, hr, hasHadamardDerivAt_of_hasFDerivAt hR.hasFDerivAt 1, V, hv, ?_⟩
  filter_upwards [he] with y hy z
  rw [add_assoc, ← eq_neg_iff_add_eq_zero]
  exact hy z

theorem nonlinear_chain {f : ℝ → ℝ} {x d v : ℝ} (hf : HasHadamardDerivAt f x d v) :
    HasRightDerivative (fun y => y * f y) x d (x * v + d * f x) := by
  have h := hf.bilevel (ℓ := fun p : ℝ × ℝ => p.1 * p.2) (hasFDerivAt_fst.mul hasFDerivAt_snd)
  convert h.hasRightDerivative using 1
  change x * v + d * f x = x * v + f x * d
  ring

noncomputable section

def shear : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
  (ContinuousLinearEquiv.refl ℝ ℝ).skewProd (.refl ℝ ℝ) ((2 : ℝ) • .id ℝ ℝ)

def covector : StrongDual ℝ (ℝ × ℝ) :=
  (3 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ

def pullback : StrongDual ℝ (ℝ × ℝ) :=
  .fst ℝ ℝ ℝ + .snd ℝ ℝ ℝ

theorem nonsymmetric_solves (d : ℝ) :
    let J := shear.toContinuousLinearMap
    let B := ContinuousLinearMap.inl ℝ ℝ ℝ
    kktJVP J B d = (-d, 2 * d) ∧
    (∀ a : StrongDual ℝ (ℝ × ℝ), a.comp J = covector ↔ a = pullback) ∧
    kktVJP J B covector d = -d ∧
    kktVJP J B covector d = covector (kktJVP J B d) := by
  intro J B
  have hi : J.IsInvertible := ⟨shear, rfl⟩
  have ha : pullback.comp J = covector := by
    apply ContinuousLinearMap.ext
    intro z
    change z.1 + (z.2 + 2 * z.1) = 3 * z.1 + z.2
    ring
  refine ⟨(kktJVP_eq_iff hi).mpr ?_, fun a => ?_, ?_, kktVJP_apply ..⟩
  · exact Prod.ext rfl (show 2 * d + 2 * -d = -(0 : ℝ) by ring)
  · exact ⟨fun h => (existsUnique_kktVJP_solve hi covector).unique h ha, fun h => h.symm ▸ ha⟩
  · rw [kktVJP_of_solve hi ha]
    change -(d + 0) = -d
    rw [add_zero]

end

end Optimlib.Examples.KKTChainRule

#print axioms Optimlib.HasHadamardDerivAt
#print axioms Optimlib.HasHadamardDerivAt.hasRightDerivative
#print axioms Optimlib.HasHadamardDerivAt.unique
#print axioms Optimlib.hasHadamardDerivAt_of_hasFDerivAt
#print axioms Optimlib.HasHadamardDerivAt.comp
#print axioms Optimlib.HasHadamardDerivAt.prodMk
#print axioms Optimlib.HasHadamardDerivAt.bilevel
#print axioms Optimlib.HasHadamardDerivAt.congr_of_eventuallyEq
#print axioms Optimlib.exists_parameterized_response
#print axioms Optimlib.hasStrictFDerivAt_residual_difference
#print axioms Optimlib.kktJVP
#print axioms Optimlib.kktVJP
#print axioms Optimlib.kktJVP_eq_iff
#print axioms Optimlib.existsUnique_kktVJP_solve
#print axioms Optimlib.kktVJP_of_solve
#print axioms Optimlib.kktVJP_apply
#print axioms Optimlib.hasFDerivAt_bilevel_kktVJP
#print axioms Optimlib.exists_strictFDerivAt_parameterizedKKT
#print axioms Optimlib.NLP.parametricKKTResidual
#print axioms Optimlib.NLP.contDiffAt_parametricKKTResidual
#print axioms Optimlib.NLP.kktSystem_residual_difference
#print axioms Optimlib.NLP.LICQ.exists_hadamard_parameterizedKKT
#print axioms Optimlib.Examples.KKTChainRule.jointly_smooth
#print axioms Optimlib.Examples.KKTChainRule.nonlinear_residual
#print axioms Optimlib.Examples.KKTChainRule.nonlinear_chain
#print axioms Optimlib.Examples.KKTChainRule.nonsymmetric_solves
