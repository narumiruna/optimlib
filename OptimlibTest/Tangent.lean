/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

open Filter Topology
open scoped RealInnerProductSpace Pointwise

namespace Optimlib.Examples

section Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

local notation "P" => coneProjection (⊤ : ProperCone ℝ H)

/-- Both projection estimates are sharp on the whole space. -/
theorem projection_estimates_top (x y : H) :
    ‖P x - P y‖ ^ 2 = ⟪x - y, P x - P y⟫ ∧ dist (P x) (P y) = dist x y := by
  have fixed (z : H) : P z = z := by
    rw [coneProjection_eq_iff_inner_le_zero]
    exact ⟨Set.mem_univ _, by simp⟩
  constructor
  · apply (coneProjection_norm_sub_sq_le_inner ⊤ x y).antisymm
    rw [fixed, fixed, real_inner_self_eq_norm_sq]
  · apply le_antisymm
    · simpa using (lipschitzWith_coneProjection (⊤ : ProperCone ℝ H)).dist_le_mul x y
    · rw [fixed, fixed]

/-- Two distinct points on the negative cone have the same projection. -/
theorem projection_difference_zero :
    coneProjection (secondOrderCone ℝ) (WithLp.toLp 2 (-1, 1)) -
      coneProjection (secondOrderCone ℝ) (WithLp.toLp 2 (-1, -1)) = 0 := by
  rw [coneProjection_secondOrderCone_eq_socPosPart, coneProjection_secondOrderCone_eq_socPosPart,
    socPosPart_of_neg_mem (by simp), socPosPart_of_neg_mem (by simp), sub_self]

end Projection

section Hadamard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "P" => coneProjection (secondOrderCone E)

theorem hadamard_fixed_direction (x d : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (P (x + h • d) - P x))
      (𝓝[>] 0) (𝓝 (socProjectionDirectionalDeriv x d)) := by
  have hd : Tendsto (fun _ : ℝ => d) (𝓝[>] (0 : ℝ)) (𝓝 d) := tendsto_const_nhds
  simpa only [Function.comp_def, id] using
    (tendsto_socProjection_slope_hadamard x d).comp (tendsto_id.prodMk hd)

theorem hadamard_varying_direction (x d v : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (P (x + h • (d + h • v)) - P x))
      (𝓝[>] 0) (𝓝 (socProjectionDirectionalDeriv x d)) := by
  have hd : Tendsto (fun h : ℝ => d + h • v) (𝓝[>] 0) (𝓝 d) := by
    have h0 : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using (tendsto_const_nhds (x := d)).add (h0.smul (tendsto_const_nhds (x := v)))
  simpa only [Function.comp_def, id] using
    (tendsto_socProjection_slope_hadamard x d).comp (tendsto_id.prodMk hd)

theorem hadamard_varying_vertex (d v : V) :
    Tendsto (fun h : ℝ => h⁻¹ • P (h • (d + h • v))) (𝓝[>] 0) (𝓝 (P d)) := by
  simpa [coneProjection_soc_of_mem 0 (secondOrderCone E).zero_mem,
    socProjectionDirectionalDeriv, coneProjection_secondOrderCone_eq_socPosPart] using
    hadamard_varying_direction 0 d v

end Hadamard

section PositiveSteps

local notation "S" => Set.Ici (0 : ℝ)

theorem ici_positive_tangent :
    1 ∈ innerTangentConeAt S 0 ∧ 1 ∈ posTangentConeAt S 0 := by
  have h : 1 ∈ innerTangentConeAt S 0 := by
    intro t ht
    refine ⟨fun _ => 1, tendsto_const_nhds, ?_⟩
    filter_upwards [ht.eventually self_mem_nhdsWithin] with i hi
    simpa using (Set.mem_Ioi.mp hi).le
  exact ⟨h, innerTangentConeAt_subset_posTangentConeAt Set.self_mem_Ici h⟩

theorem ici_negative_not_tangent :
    -1 ∉ posTangentConeAt S 0 ∧ -1 ∉ innerTangentConeAt S 0 := by
  have h : -1 ∉ posTangentConeAt S 0 := by
    intro hd
    obtain ⟨t, ht, v, hv, hmem⟩ := (mem_posTangentConeAt_iff_exists_tendsto Set.self_mem_Ici).mp hd
    obtain ⟨i, hi, hvi, hmi⟩ := ((ht.eventually self_mem_nhdsWithin).and
      ((hv.eventually_lt_const (by norm_num : (-1 : ℝ) < 0)).and hmem)).exists
    exact (mul_neg_of_pos_of_neg (Set.mem_Ioi.mp hi) hvi).not_ge (by simpa using hmi)
  exact ⟨h, fun hd => h (innerTangentConeAt_subset_posTangentConeAt Set.self_mem_Ici hd)⟩

local notation "Ray" => EuclideanSpace ℝ (Fin 0)

theorem tangent_fin_zero (a : ℝ) :
    WithLp.toLp 2 (a, (0 : Ray)) ∈ posTangentConeAt (secondOrderCone Ray) 0 ↔ 0 ≤ a := by
  rw [posTangentConeAt_soc_zero]
  simp

end PositiveSteps

-- The spatial component is the Euclidean plane. The two points are reflected
-- boundary points; the direction is transverse to their common spatial axis.
local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "K" => (secondOrderCone Plane : Set V)
local notation "P" => coneProjection (secondOrderCone Plane)
local notation "Ω" => socComplementaritySet Plane
local notation "X" => (WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0)) : V)
local notation "Y" => (WithLp.toLp 2 (1, WithLp.toLp 2 (-1, 0)) : V)
local notation "D" => (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1)) : V)

/-- The direction approaches the negative scalar axis with a transverse perturbation. -/
theorem hadamard_varying_boundary_out :
    Tendsto (fun h : ℝ => h⁻¹ • (P (X + h • (-socUnit Plane + h • D)) - P X))
      (𝓝[>] 0) (𝓝 ((-1 / 2 : ℝ) • X)) := by
  have hd : socProjectionDirectionalDeriv X (-socUnit Plane) = (-1 / 2 : ℝ) • X := by
    norm_num [socProjectionDirectionalDeriv, NormedSpace.normalize, socUnit, socFrameMin,
      WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply, WithLp.ext_iff]
  simpa only [hd] using hadamard_varying_direction X (-socUnit Plane) D

theorem hadamard_varying_boundary_tangent (v : V) :
    Tendsto (fun h : ℝ => h⁻¹ • (P (X + h • (D + h • v)) - P X)) (𝓝[>] 0) (𝓝 D) := by
  have hd : socProjectionDirectionalDeriv X D = D := by
    norm_num [socProjectionDirectionalDeriv, NormedSpace.normalize, WithLp.prod_norm_eq_of_L2,
      WithLp.prod_inner_apply]
  simpa only [hd] using hadamard_varying_direction X D v

theorem tangent_transverse : D ∈ posTangentConeAt K X ∧ D ∈ frontier (posTangentConeAt K X) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_soc_boundary hx (by simp),
    mem_frontier_posTangentConeAt_soc_boundary hx (by simp)]
  norm_num [socReflect, WithLp.prod_inner_apply]

theorem tangent_negative_transverse : D ∈ frontier (posTangentConeAt (-K) (-X)) := by
  rw [mem_frontier_posTangentConeAt_neg_soc_boundary (by norm_num [WithLp.prod_norm_eq_of_L2])
    (by simp)]
  norm_num [socReflect, WithLp.prod_inner_apply]

local notation "e₀" => socUnit Plane

theorem complementarity_vertex_axes :
    (e₀, 0) ∈ posTangentConeAt Ω (0, 0) ∧ (0, e₀) ∈ posTangentConeAt Ω (0, 0) ∧
      (e₀, e₀) ∉ posTangentConeAt Ω (0, 0) := by
  simp only [mem_posTangentConeAt_socComplementaritySet_zero]
  simp [socComplementaritySet, socUnit, WithLp.prod_inner_apply]

/-- The midpoint of the two feasible axial directions is not complementary. -/
theorem complementarity_tangent_not_convex : ¬ Convex ℝ (posTangentConeAt Ω (0, 0)) := by
  intro h
  obtain ⟨hx, hy, _⟩ := complementarity_vertex_axes
  have hm := h.midpoint_mem hx hy
  rw [midpoint_eq_smul_add, Prod.mk_add_mk, add_zero, zero_add, Prod.smul_mk,
    mem_posTangentConeAt_socComplementaritySet_zero] at hm
  have horth := hm.2.2
  norm_num [invOf_eq_inv, real_inner_smul_left, real_inner_smul_right,
    socUnit, WithLp.prod_inner_apply] at horth

/-- A strictly inward move forces the other component to stay zero. -/
theorem complementarity_boundary_inward :
    (e₀, 0) ∈ posTangentConeAt Ω (X, 0) ∧ (e₀, Y) ∉ posTangentConeAt Ω (X, 0) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_socComplementaritySet_left hx (by simp),
    mem_posTangentConeAt_socComplementaritySet_left hx (by simp),
    mem_posTangentConeAt_soc_boundary hx (by simp)]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply, WithLp.ext_iff]

/-- A tangential move allows the other component to follow the reflected ray. -/
theorem complementarity_boundary_ray : (D, Y) ∈ posTangentConeAt Ω (X, 0) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_socComplementaritySet_left hx (by simp)]
  refine Or.inr ⟨?_, 1, by simp, ?_⟩
  · norm_num [socReflect, WithLp.prod_inner_apply]
  · simp [socReflect, WithLp.ext_iff]

theorem complementarity_boundary_swap : (Y, D) ∈ posTangentConeAt Ω (0, X) :=
  (mem_posTangentConeAt_socComplementaritySet_swap X 0 D Y).mpr complementarity_boundary_ray

/-- A negative multiple is not on the reflected ray. -/
theorem complementarity_boundary_negative_ray : (-Y, D) ∉ posTangentConeAt Ω (0, X) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_socComplementaritySet_right hx (by simp)]
  rintro (⟨_, he⟩ | ⟨_, c, hc, he⟩)
  · have h := congrArg WithLp.fst he
    norm_num at h
  · have h := congrArg WithLp.fst he
    norm_num [socReflect] at h
    linarith

/-- Both directions are tangential, but their transverse components must be opposite. -/
theorem complementarity_boundary_uncoupled :
    D ∈ frontier (posTangentConeAt K X) ∧ D ∈ frontier (posTangentConeAt K Y) ∧
      (D, D) ∉ posTangentConeAt Ω (X, Y) := by
  refine ⟨tangent_transverse.2, ?_, ?_⟩
  · rw [mem_frontier_posTangentConeAt_soc_boundary (by norm_num [WithLp.prod_norm_eq_of_L2])
      (by simp)]
    norm_num [socReflect, WithLp.prod_inner_apply]
  · have hxy : (X, Y) ∈ Ω := by
      norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply]
    rw [mem_posTangentConeAt_socComplementaritySet_both hxy (by simp) (by simp)]
    rintro ⟨_, _, c, hc⟩
    have h := congrArg (fun z : V => z.snd.snd) hc
    norm_num [socReflect] at h

end Optimlib.Examples
