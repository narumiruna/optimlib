/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- The projection, QP certificates, KKT points and unit projected steps all give
`(3, 0, 5)`. The multiplier on the only active inequality is `2`. -/
theorem orthant_nearestPoint_agreement :
    let z : V := !₂[3, -2, 5]
    let p : V := !₂[3, 0, 5]
    let K := nonnegOrthant (Fin 3)
    let Q := ContinuousLinearMap.id ℝ V
    let a (i : Fin 3) : V := EuclideanSpace.single i (-1)
    let d : Empty → V := 0
    let f := quadraticObjective Q z
    let g (i : Fin 3) (x : V) := ⟪a i, x⟫
    let h (_ : Empty) (_ : V) : ℝ := 0
    coneProjection K z = p ∧
      minimizers (halfSquaredDist z) (K : Set V) = {p} ∧
      minimizers f (qpFeasible a 0 d 0) = {p} ∧
      QPCertificate Q z a 0 d 0 p ![0, 2, 0] 0 ∧
      NLP.KKT f g h p ![0, 2, 0] 0 ∧
      {x | ∃ μ ν, QPCertificate Q z a 0 d 0 x μ ν} = {p} ∧
      {x | ∃ μ ν, NLP.KKT f g h x μ ν} = {p} ∧
      ∀ x, minimizers (halfSquaredDist (x - (1 : ℝ) • gradient f x))
        (qpFeasible a 0 d 0) = {p} := by
  intro z p K Q a d f g h
  have hp : coneProjection K z = p := by
    rw [coneProjection_nonnegOrthant]
    ext i
    change (z i)⁺ = p i
    fin_cases i <;> norm_num [z, p, posPart_def]
  have hm : minimizers (halfSquaredDist z) (K : Set V) = {p} := by
    ext x
    rw [mem_minimizers_iff_coneProjection, hp, Set.mem_singleton_iff, eq_comm]
  have heq : qpFeasible a 0 d 0 = (K : Set V) := by
    ext x
    simp [mem_qpFeasible_iff, a, K, EuclideanSpace.inner_single_left]
  have hq : minimizers f (qpFeasible a 0 d 0) = {p} := by
    rw [heq, minimizers_quadraticObjective_id, hm]
  obtain ⟨hmin, huniq⟩ := Set.eq_singleton_iff_unique_mem.mp hq
  have hc : QPCertificate Q z a 0 d 0 p ![0, 2, 0] 0 := by
    refine ⟨hmin.1, ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num [a, p, EuclideanSpace.inner_single_left]
    · ext i
      fin_cases i <;> norm_num [Q, a, p, z, Fin.sum_univ_three]
  have hs (u v : V) : ⟪Q u, v⟫ = ⟪u, Q v⟫ := rfl
  have hpos (u : V) : 0 ≤ ⟪Q u, u⟫ := real_inner_self_nonneg
  have hk : NLP.KKT f g h p ![0, 2, 0] 0 := by
    simpa [f, g, h, d] using hc.kkt hs
  refine ⟨hp, hm, hq, hc, hk, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, _, hc⟩, ?_⟩,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨_, _, hk⟩, ?_⟩, ?_⟩
  · rintro x ⟨μ, ν, hx⟩
    exact huniq x (hx.mem_minimizers hs hpos)
  · rintro x ⟨μ, ν, hx⟩
    have hx' := hx.mem_minimizers (convexOn_quadraticObjective hpos z)
      (fun i => (innerSL ℝ (a i)).toLinearMap.convexOn convex_univ) (fun j => nomatch j)
      (hasGradientAt_quadraticObjective hs z x).differentiableAt
      (fun i => (innerSL ℝ (a i)).differentiableAt)
    apply huniq x
    simpa [qpFeasible, g, h, d] using hx'
  · intro x
    have hgrad : gradient f x = gradient (halfSquaredDist z) x :=
      (hasGradientAt_quadraticObjective hs z x).gradient.trans
        (hasGradientAt_halfSquaredDist z x).gradient.symm
    ext y
    rw [hgrad, heq, projectedGradient_halfSquaredDist_iff, hm]

/-- Fixing the third coordinate to zero changes the projection. The residual `p - z`
belongs to the positive dual, but not to the primal cone, and its negative fails dual feasibility. -/
theorem nearestPoint_nonselfdual_residual :
    let z : V := !₂[3, -2, 5]
    let p : V := !₂[3, 0, 0]
    let R := ProperCone.nonneg ℝ ℝ
    let K := productCone ![R, R, ⊥]
    let D := ProperCone.innerDual (K : Set V)
    D ≠ K ∧ p - z ∈ D ∧ p - z ∉ K ∧ z - p ∉ D ∧
      coneProjection K z = p ∧ p ∈ minimizers (halfSquaredDist z) (K : Set V) := by
  intro z p R K D
  have hK (x : V) : x ∈ K ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 2 = 0 := by
    simp [K, R, mem_productCone, Fin.forall_fin_succ]
  have hd : p - z ∈ D := by
    rw [ProperCone.mem_innerDual]
    intro x hx
    obtain ⟨_, hx₁, hx₂⟩ := (hK x).mp hx
    norm_num [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, p, z, hx₂, hx₁]
  have hn : p - z ∉ K := by norm_num [hK, p, z]
  have hm : p ∈ minimizers (halfSquaredDist z) (K : Set V) := by
    rw [mem_minimizers_iff_coneComplementarity]
    refine ⟨by norm_num [hK, p], hd, ?_⟩
    norm_num [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, p, z]
  refine ⟨fun he => hn (he ▸ hd), hd, hn, ?_,
    (mem_minimizers_iff_coneProjection K z p).mp hm, hm⟩
  intro h
  have hw : (!₂[0, 1, 0] : V) ∈ K := by norm_num [hK]
  have := (ProperCone.mem_innerDual.mp h) hw
  norm_num [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, p, z] at this

end Optimlib.Examples

#print axioms Optimlib.Examples.orthant_nearestPoint_agreement
#print axioms Optimlib.Examples.nearestPoint_nonselfdual_residual
