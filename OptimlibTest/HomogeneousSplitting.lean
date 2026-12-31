import Optimlib

set_option autoImplicit false

open Filter Metric Topology
open scoped RealInnerProductSpace

namespace Optimlib.Examples.HomogeneousSplitting

private def point (x y τ : ℝ) : HomogeneousSpace ℝ ℝ :=
  WithLp.toLp 2 (x, WithLp.toLp 2 (y, τ))

theorem scalar_fixed_point :
    let K := ProperCone.nonneg ℝ ℝ
    let A := ContinuousLinearMap.id ℝ ℝ
    let T := homogeneousDR K A 0 1
    let u := point 0 (-1) 1
    let w := point (-2) (-1) 1
    T w = w ∧ coneProjection (homogeneousCone K ℝ) w = u ∧ T (point 2 (-1) 1) ≠ point 2 (-1) 1 := by
  intro K A T u w
  have hu : IsHomogeneousSolution K A 0 1 u.fst u.snd.fst u.snd.snd := by
    refine ⟨K.zero_mem, zero_le_one, ProperCone.mem_innerDual.mpr fun x hx => ?_, ?_, ?_⟩
    · change 0 ≤ x at hx
      norm_num [u, point, A, Real.inner_apply]
      positivity
    · simp [u, point]
    · simp [u, point]
  have he : u - homogeneousOperator A 0 1 u = w := by
    norm_num [homogeneousOperator_apply, u, w, point, A, WithLp.ext_iff, Prod.ext_iff]
  have h := homogeneousDR_of_solution K A 0 1 u hu
  rw [he] at h
  refine ⟨h.1, h.2, fun hbad => ?_⟩
  let v := point 2 (-1) 1
  have hv : coneProjection (homogeneousCone K ℝ) v = v := by
    rw [coneProjection_eq_iff_inner_le_zero, mem_homogeneousCone]
    exact ⟨by norm_num [K, v, point], by simp⟩
  have hpr := ((homogeneousDR_fixedPoint_iff K A 0 1 v).mp hbad).1.2.2.2.1
  rw [hv] at hpr
  norm_num [v, point, A] at hpr

theorem zero_start {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (k : ℕ) :
    let T := homogeneousDR K A b c
    let u := coneProjection (homogeneousCone K Y) (T^[k] 0)
    IsHomogeneousSolution K A b c u.fst u.snd.fst u.snd.snd ∧
      u.snd.snd = 0 ∧ ⟪b, u.snd.fst⟫ - ⟪c, u.fst⟫ = 0 := by
  have hz : coneProjection (homogeneousCone K Y) 0 = 0 := by
    simpa only [map_zero, sub_zero] using
      (homogeneousDR_of_solution K A b c 0 (isHomogeneousSolution_zero K A b c)).2
  have he : (homogeneousDR K A b c)^[k] 0 = 0 :=
    Function.IsFixedPt.iterate (homogeneousDR_zero K A b c) k
  simp only [he, hz, WithLp.zero_fst, WithLp.zero_snd, isHomogeneousSolution_zero,
    inner_zero_right, sub_zero, and_self]

variable {ι : Type*} [Fintype ι] {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
local notation "V" => HomogeneousSpace (EuclideanSpace ℝ ι) Y

theorem lp_projection [CompleteSpace Y] (u : V) :
    coneProjection (homogeneousCone (nonnegOrthant ι) Y) u =
      WithLp.toLp 2 (u.fst⁺, WithLp.toLp 2 (u.snd.fst, max u.snd.snd 0)) := by
  rw [coneProjection_homogeneousCone, coneProjection_nonnegOrthant]

theorem lp_rate_and_residual [FiniteDimensional ℝ Y] (A : EuclideanSpace ℝ ι →L[ℝ] Y)
    (b : Y) (c : EuclideanSpace ℝ ι) (w : V) :
    let T := homogeneousDR (nonnegOrthant ι) A b c
    let J := coneProjection (homogeneousCone (nonnegOrthant ι) Y)
    ∃ M q : ℝ, 0 < M ∧ 0 < q ∧ q < 1 ∧ ∀ k : ℕ,
      infDist (T^[k] w) {u | T u = u} ≤ M * q ^ k ∧
      (↑k + 1 : ℝ) * ‖homogeneousResolvent A b c (reflectedResolvent J (T^[k] w)) -
        J (T^[k] w)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  obtain ⟨M, q, hM, hq, hq', hr⟩ := homogeneousDR_linearRate_nonnegOrthant A b c w
  refine ⟨M, q, hM, hq, hq', fun k => ⟨hr k, ?_⟩⟩
  simpa only [sub_zero] using homogeneousDR_residual_sq_le (nonnegOrthant ι) A b c
    (homogeneousDR_zero _ A b c) w k

end Optimlib.Examples.HomogeneousSplitting

#print axioms Optimlib.HomogeneousSpace
#print axioms Optimlib.homogeneousCone
#print axioms Optimlib.HomogeneousSpace.inner_eq
#print axioms Optimlib.mem_homogeneousCone
#print axioms Optimlib.mem_innerDual_homogeneousCone
#print axioms Optimlib.coneProjection_homogeneousCone
#print axioms Optimlib.homogeneousOperator
#print axioms Optimlib.homogeneousOperator_apply
#print axioms Optimlib.inner_homogeneousOperator_self
#print axioms Optimlib.adjoint_homogeneousOperator
#print axioms Optimlib.isHomogeneousSolution_iff_mem
#print axioms Optimlib.isHomogeneousSolution_iff_projection
#print axioms Optimlib.bijective_id_add_homogeneousOperator
#print axioms Optimlib.homogeneousResolvent
#print axioms Optimlib.homogeneousResolvent_eq_iff
#print axioms Optimlib.isFirmlyNonexpansive_homogeneousResolvent
#print axioms Optimlib.homogeneousDR
#print axioms Optimlib.isAveraged_homogeneousDR
#print axioms Optimlib.homogeneousDR_fixedPoint_iff
#print axioms Optimlib.homogeneousDR_of_solution
#print axioms Optimlib.homogeneousDR_zero
#print axioms Optimlib.exists_tendsto_homogeneousDR
#print axioms Optimlib.homogeneousDR_residual_sq_le
#print axioms Optimlib.IsPolyhedralSet.coneProjection_graph
#print axioms Optimlib.homogeneousDR_graph_of_polyhedral
#print axioms Optimlib.homogeneousDR_linearRate_of_polyhedral
#print axioms Optimlib.isPolyhedralSet_nonnegOrthant
#print axioms Optimlib.homogeneousDR_linearRate_nonnegOrthant
#print axioms Optimlib.Examples.HomogeneousSplitting.scalar_fixed_point
#print axioms Optimlib.Examples.HomogeneousSplitting.zero_start
#print axioms Optimlib.Examples.HomogeneousSplitting.lp_projection
#print axioms Optimlib.Examples.HomogeneousSplitting.lp_rate_and_residual
