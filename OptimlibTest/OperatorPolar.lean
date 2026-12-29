import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology

namespace Optimlib.Examples.OperatorPolar

noncomputable def line (a : ℝ) := a • ContinuousLinearMap.id ℝ ℝ

theorem scalar_zero : operatorPolar (line 0) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  exact operatorPolar_apply_of_mem_ker (by simp [line])

theorem scalar_negative (x : ℝ) : operatorPolar (line (-3)) x = -x := by
  have h : (line (-3)).adjoint (line (-3) x) = (9 : ℝ) • x := by
    simp [line, ContinuousLinearMap.adjoint_id]
    ring
  rw [operatorPolar_apply_of_eigenvector (by norm_num) h,
    show Real.sqrt 9 = 3 by rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num]
  simp [line]

theorem discontinuous_at_rank_change : ¬ ContinuousAt operatorPolar (line 0) := by
  intro hc
  have hm : Continuous line := continuous_id.smul continuous_const
  have ht := (hc.comp hm.continuousAt).clm_apply (continuousAt_const (y := (1 : ℝ)))
  have he : ∀ᶠ a in 𝓝[>] (0 : ℝ), operatorPolar (line a) 1 = 1 := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    have h : (line a).adjoint (line a 1) = a ^ 2 • (1 : ℝ) := by
      simp [line, ContinuousLinearMap.adjoint_id, pow_two]
    rw [operatorPolar_apply_of_eigenvector (pow_pos ha _) h, Real.sqrt_sq ha.le]
    exact inv_smul_smul₀ ha.ne' _
  have hz : Tendsto (fun a => operatorPolar (line a) 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : operatorPolar (line 0) 1 = 0 := by rw [scalar_zero]; rfl
    have h' : Tendsto (fun a => operatorPolar (line a) 1) (𝓝[>] (0 : ℝ))
        (𝓝 (operatorPolar (line 0) 1)) := ht.continuousWithinAt
    rwa [h0] at h'
  exact zero_ne_one (tendsto_nhds_unique hz (tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)))

theorem polar_projection (C : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) :
    operatorPolar C.starProjection = C.starProjection := by
  let P := C.starProjection
  have hd : P.adjoint = P := by
    ext v : 1
    apply ext_inner_left ℝ
    intro w
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact C.starProjection_isSymmetric _ _
  have h (v : EuclideanSpace ℝ (Fin 2)) : P (P v) = P v :=
    Submodule.starProjection_eq_self_iff.mpr (C.starProjection_apply_mem v)
  apply ContinuousLinearMap.ext
  intro v
  have hp : P.adjoint (P (P v)) = (1 : ℝ) • P v := by rw [hd, h, h, one_smul]
  have hq := operatorPolar_apply_of_eigenvector zero_lt_one hp
  rw [Real.sqrt_one, inv_one, one_smul, h] at hq
  have hz : P (v - P v) = 0 := by rw [map_sub, h, sub_self]
  have ho := operatorPolar_apply_of_mem_ker hz
  rw [map_sub, sub_eq_zero] at ho
  exact ho.trans hq

#print axioms Optimlib.exists_positive_sqrt
#print axioms Optimlib.operatorSqrt
#print axioms Optimlib.operatorSqrt_spec
#print axioms Optimlib.operatorSqrt_apply_of_eigenvector
#print axioms Optimlib.operatorSqrt_sq
#print axioms Optimlib.operatorSqrt_invertible
#print axioms Optimlib.contDiffAt_operatorSqrt_comp
#print axioms Optimlib.augmentedGram
#print axioms Optimlib.augmentedGram_positive
#print axioms Optimlib.augmentedGram_injective
#print axioms Optimlib.operatorPolar
#print axioms Optimlib.operatorPolar_apply_of_mem_ker
#print axioms Optimlib.operatorPolar_apply_of_eigenvector
#print axioms Optimlib.gram_invertible
#print axioms Optimlib.starProjection_range_eq_of_injective
#print axioms Optimlib.contDiffAt_adjoint
#print axioms Optimlib.contDiffAt_rangeProjection
#print axioms Optimlib.contDiffAt_kerProjection
#print axioms Optimlib.contDiffAt_operatorPolar
#print axioms line
#print axioms scalar_zero
#print axioms scalar_negative
#print axioms discontinuous_at_rank_change
#print axioms polar_projection

end Optimlib.Examples.OperatorPolar
