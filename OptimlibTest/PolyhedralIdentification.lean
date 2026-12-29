import Optimlib

set_option autoImplicit false

open Filter
open scoped Topology RealInnerProductSpace

namespace Optimlib.Examples.PolyhedralIdentification

noncomputable section

open Mixed

local notation "E" => EuclideanSpace ℝ (Fin 3)

def B : E →L[ℝ] E :=
  (EuclideanSpace.proj 0).smulRight (!₂[1, 1, 0] : E) +
    (EuclideanSpace.proj 1).smulRight (!₂[0, 0, 1] : E)

def A : E →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.proj 2).smulRight (!₂[1] : EuclideanSpace ℝ (Fin 1))

def d : E := !₂[0, 0, 1]

def u : E := !₂[1, 0, 2]

local notation "P" => polyhedron B d A 0

private theorem B_apply (x : E) : B x = !₂[x 0, x 0, x 1] := by
  ext i
  fin_cases i <;> simp [B]

private theorem A_apply (x : E) : A x = !₂[x 2] := by
  ext i
  fin_cases i
  simp [A]

theorem lower_dimensional (x : E) : x ∈ P ↔ x 0 ≤ 0 ∧ x 1 ≤ 1 ∧ x 2 = 0 := by
  change (∀ i, B x i ≤ d i) ∧ A x = 0 ↔ _
  rw [B_apply, A_apply, PiLp.ext_iff]
  norm_num [Fin.forall_fin_succ, d, and_assoc]

private theorem zero_mem : (0 : E) ∈ P := (lower_dimensional _).mpr (by norm_num)

theorem duplicate_active : {i | B 0 i = d i} = ({0, 1} : Set (Fin 3)) := by
  ext i
  fin_cases i <;> norm_num [d]

theorem face : minimalFaceAt P 0 = {x : E | x 0 = 0 ∧ x 1 ≤ 1 ∧ x 2 = 0} := by
  ext x
  rw [mem_minimalFaceAt_iff zero_mem, lower_dimensional, duplicate_active, B_apply]
  norm_num [d, Set.insert_subset_iff, Set.singleton_subset_iff]
  grind

theorem relative_interior :
    intrinsicInterior ℝ (minimalFaceAt P 0) = {x : E | x 0 = 0 ∧ x 1 < 1 ∧ x 2 = 0} := by
  ext x
  rw [mem_intrinsicInterior_minimalFaceAt_iff zero_mem, lower_dimensional, duplicate_active,
    B_apply, Set.ext_iff]
  norm_num [Fin.forall_fin_succ, d]
  grind

theorem tangent :
    posTangentConeAt (intrinsicInterior ℝ (minimalFaceAt P 0)) 0 =
      {v : E | v 0 = 0 ∧ v 2 = 0} := by
  rw [posTangentConeAt_intrinsicInterior_minimalFaceAt zero_mem, duplicate_active]
  ext v
  rw [SetLike.mem_coe, mem_activeKernel_iff, A_apply, B_apply, PiLp.ext_iff]
  norm_num [Fin.forall_fin_succ, and_comm]

theorem normal (v : E) : v ∈ regularNormalConeAt P 0 ↔ 0 ≤ v 0 ∧ v 1 = 0 := by
  rw [mem_regularNormalConeAt_iff_of_convex convex_polyhedron, and_iff_right zero_mem]
  constructor
  · intro h
    have h₀ := h !₂[-1, 0, 0] ((lower_dimensional _).mpr (by norm_num))
    have h₁ := h !₂[0, 1, 0] ((lower_dimensional _).mpr (by norm_num))
    have h₂ := h !₂[0, -1, 0] ((lower_dimensional _).mpr (by norm_num))
    norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three] at h₀ h₁ h₂
    exact ⟨h₀, le_antisymm h₁ h₂⟩
  · rintro ⟨h₀, h₁⟩ x hx
    obtain ⟨hx₀, _, hx₂⟩ := (lower_dimensional x).mp hx
    simpa [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, h₁, hx₂] using
      mul_nonpos_of_nonpos_of_nonneg hx₀ h₀

theorem strict_normal : u ∈ intrinsicInterior ℝ (regularNormalConeAt P 0) := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hle : affineSpan ℝ (regularNormalConeAt P 0) ≤ AffineSubspace.mk' 0 L.ker := by
    refine affineSpan_le.mpr fun v hv => AffineSubspace.mem_mk'.mpr ?_
    rw [vsub_eq_sub, sub_zero]
    exact ((normal v).mp hv).2
  refine mem_intrinsicInterior_iff_nhdsWithin.mpr ⟨(normal u).mpr (by norm_num [u]), ?_⟩
  have hc : Continuous (fun v : E => v 0) := (EuclideanSpace.proj 0).continuous
  have hpos := (hc.tendsto u).eventually_const_lt (show 0 < u 0 by norm_num [u])
  filter_upwards [self_mem_nhdsWithin, hpos.filter_mono nhdsWithin_le_nhds] with v hv hv₀
  have h := AffineSubspace.mem_mk'.mp (hle hv)
  rw [vsub_eq_sub, sub_zero] at h
  exact (normal v).mpr ⟨hv₀.le, h⟩

theorem nonunique_multipliers :
    let valid (μ : E) := 0 ≤ μ ∧ (∀ i, μ i * (B 0 i - d i) = 0) ∧
      B.adjoint μ + A.adjoint (!₂[2] : EuclideanSpace ℝ (Fin 1)) = u
    ∃ μ ν, μ ≠ ν ∧ valid μ ∧ valid ν := by
  refine ⟨!₂[1, 0, 0], !₂[1 / 2, 1 / 2, 0], ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro he
    have h := congrArg (fun v : E => v 0) he
    norm_num at h
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [d]
  · refine ext_inner_right ℝ fun x => ?_
    rw [inner_add_left, B.adjoint_inner_left, A.adjoint_inner_left, B_apply, A_apply]
    norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, u]
  · intro i; fin_cases i <;> norm_num
  · intro i; fin_cases i <;> norm_num [d]
  · refine ext_inner_right ℝ fun x => ?_
    rw [inner_add_left, B.adjoint_inner_left, A.adjoint_inner_left, B_apply, A_apply]
    norm_num [PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, u]
    ring

private theorem step_iff (x y c : E) :
    y = proximalGradientStep (halfSquaredDist c) (convexIndicator P) (1 / 2) x ↔
      y ∈ P ∧ ∀ w ∈ P, ⟪x - (1 / 2 : ℝ) • (x - c) - y, w - y⟫ ≤ 0 := by
  rw [eq_comm, proximalGradientStep, (hasGradientAt_halfSquaredDist c x).gradient,
    prox_convexIndicator_eq_iff ⟨0, zero_mem⟩ isClosed_polyhedron convex_polyhedron (by norm_num),
    mem_minimizers_halfSquaredDist_iff_mem_regularNormalConeAt convex_polyhedron,
    mem_regularNormalConeAt_iff_of_convex convex_polyhedron]

private theorem lip (c : E) : LipschitzWith 1 (gradient (halfSquaredDist c)) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [(hasGradientAt_halfSquaredDist c x).gradient, (hasGradientAt_halfSquaredDist c y).gradient]
  simp

def orbit (k : ℕ) : E := !₂[if k = 0 then -1 else 0, (1 / 2) ^ k, 0]

theorem orbit_step (k : ℕ) : orbit (k + 1) =
    proximalGradientStep (halfSquaredDist u) (convexIndicator P) (1 / 2) (orbit k) := by
  rw [step_iff]
  constructor
  · rw [lower_dimensional]
    norm_num [orbit]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  · intro w hw
    obtain ⟨hw₀, _, hw₂⟩ := (lower_dimensional w).mp hw
    norm_num [orbit, u, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_three, hw₂]
    rw [pow_succ]
    split <;> linarith

private theorem decay :
    Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem identifies_both_duplicates :
    Tendsto orbit atTop (𝓝 0) ∧ (∀ k, orbit k ≠ 0) ∧
      {i | B (orbit 0) i = d i} = ({2} : Set (Fin 3)) ∧
      ∀ᶠ k in atTop, minimalFaceAt P (orbit k) = minimalFaceAt P 0 ∧
        {i | B (orbit k) i = d i} = ({0, 1} : Set (Fin 3)) := by
  have hz : Tendsto orbit atTop (𝓝 0) := by
    have h := decay.smul_const (!₂[0, 1, 0] : E)
    rw [zero_smul] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    ext i
    fin_cases i <;> simp [orbit, hk.ne']
  refine ⟨hz, ?_, ?_, ?_⟩
  · intro k he
    have h := congrArg (fun v : E => v 1) he
    norm_num [orbit] at h
  · ext i
    fin_cases i <;> norm_num [B_apply, orbit, d]
  · have hu : -gradient (halfSquaredDist u) 0 ∈ intrinsicInterior ℝ (regularNormalConeAt P 0) := by
      simpa [(hasGradientAt_halfSquaredDist u 0).gradient] using strict_normal
    filter_upwards [proximalGradient_identifies (lip u) (by norm_num) orbit_step hz hu] with k hk
    exact ⟨hk.2.1, hk.2.2.trans duplicate_active⟩

def boundaryOrbit (k : ℕ) : E := (1 / 2 : ℝ) ^ k • (!₂[-1, 0, 0] : E)

theorem boundary_step (k : ℕ) : boundaryOrbit (k + 1) =
    proximalGradientStep (halfSquaredDist 0) (convexIndicator P) (1 / 2) (boundaryOrbit k) := by
  rw [step_iff]
  constructor
  · rw [lower_dimensional]
    norm_num [boundaryOrbit]
  · intro w _
    have he : boundaryOrbit k - (1 / 2 : ℝ) • (boundaryOrbit k - 0) -
        boundaryOrbit (k + 1) = 0 := by
      rw [boundaryOrbit, boundaryOrbit, pow_succ]
      module
    rw [he, inner_zero_left]

theorem boundary_never_identifies :
    Tendsto boundaryOrbit atTop (𝓝 0) ∧
      (∀ k, {i | B (boundaryOrbit k) i = d i} = ∅ ∧
        minimalFaceAt P (boundaryOrbit k) ≠ minimalFaceAt P 0) ∧
      (0 : E) ∈ regularNormalConeAt P 0 ∧
      (0 : E) ∉ intrinsicInterior ℝ (regularNormalConeAt P 0) := by
  have hz : Tendsto boundaryOrbit atTop (𝓝 0) := by
    unfold boundaryOrbit
    simpa only [zero_smul] using decay.smul_const (!₂[-1, 0, 0] : E)
  have hne (k : ℕ) : minimalFaceAt P (boundaryOrbit k) ≠ minimalFaceAt P 0 := by
    intro h
    have hm := mem_minimalFaceAt P (boundaryOrbit k)
    rw [h, face] at hm
    have h₀ := hm.1
    norm_num [boundaryOrbit] at h₀
  refine ⟨hz, fun k => ⟨?_, hne k⟩, zero_mem_regularNormalConeAt_iff.mpr zero_mem, fun h => ?_⟩
  · ext i
    fin_cases i <;> norm_num [B_apply, boundaryOrbit, d]
  · have hu : -gradient (halfSquaredDist (0 : E)) 0 ∈
        intrinsicInterior ℝ (regularNormalConeAt P 0) := by
      simpa [(hasGradientAt_halfSquaredDist (0 : E) 0).gradient] using h
    obtain ⟨k, hk⟩ := (proximalGradient_identifies (lip 0) (by norm_num) boundary_step hz hu).exists
    exact hne k hk.2.1

end

end Optimlib.Examples.PolyhedralIdentification

#print axioms Optimlib.minimalFaceAt
#print axioms Optimlib.mem_minimalFaceAt
#print axioms Optimlib.convex_minimalFaceAt
#print axioms Optimlib.isExtreme_minimalFaceAt
#print axioms Optimlib.minimalFaceAt_eq_of_mem_intrinsicInterior
#print axioms Optimlib.Mixed.activeKernel
#print axioms Optimlib.Mixed.mem_activeKernel_iff
#print axioms Optimlib.Mixed.mem_minimalFaceAt_iff
#print axioms Optimlib.Mixed.mem_intrinsicInterior_minimalFaceAt_iff
#print axioms Optimlib.Mixed.eventually_mem_intrinsicInterior_minimalFaceAt_iff
#print axioms Optimlib.Mixed.posTangentConeAt_intrinsicInterior_minimalFaceAt
#print axioms Optimlib.Mixed.regularNormalConeAt_polyhedron
#print axioms Optimlib.Mixed.vectorSpan_regularNormalConeAt
#print axioms Optimlib.IsPolyhedralSet.isPartlySmoothAt_convexIndicator
#print axioms Optimlib.IsPolyhedralSet.identifies_minimalFaceAt
#print axioms Optimlib.Mixed.identifies_active
#print axioms Optimlib.Mixed.proximalGradient_identifies
#print axioms Optimlib.Examples.PolyhedralIdentification.lower_dimensional
#print axioms Optimlib.Examples.PolyhedralIdentification.duplicate_active
#print axioms Optimlib.Examples.PolyhedralIdentification.face
#print axioms Optimlib.Examples.PolyhedralIdentification.relative_interior
#print axioms Optimlib.Examples.PolyhedralIdentification.tangent
#print axioms Optimlib.Examples.PolyhedralIdentification.normal
#print axioms Optimlib.Examples.PolyhedralIdentification.strict_normal
#print axioms Optimlib.Examples.PolyhedralIdentification.nonunique_multipliers
#print axioms Optimlib.Examples.PolyhedralIdentification.orbit_step
#print axioms Optimlib.Examples.PolyhedralIdentification.identifies_both_duplicates
#print axioms Optimlib.Examples.PolyhedralIdentification.boundary_step
#print axioms Optimlib.Examples.PolyhedralIdentification.boundary_never_identifies
