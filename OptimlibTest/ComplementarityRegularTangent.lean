/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

section ComplementarityRegularTangent

local notation "Plane" => WithLp 2 (ℝ × ℝ)
local notation "V" => WithLp 2 (ℝ × Plane)
local notation "Ω" => socComplementaritySet Plane
local notation "X" => (WithLp.toLp 2 (1, WithLp.toLp 2 (1, 0)) : V)
local notation "Y" => (WithLp.toLp 2 (1, WithLp.toLp 2 (-1, 0)) : V)
local notation "D" => (WithLp.toLp 2 (0, WithLp.toLp 2 (0, 1)) : V)
local notation "U" => socUnit Plane

/-- Even with no spatial coordinates, only the interior component may move. -/
theorem complementarity_clarke_interior_axes :
    let e := socUnit (EuclideanSpace ℝ (Fin 0))
    let S := socComplementaritySet (EuclideanSpace ℝ (Fin 0))
    (-e, 0) ∈ clarkeTangentConeAt S (e, 0) ∧ (e, 0) ∉ clarkeTangentConeAt S (0, e) := by
  dsimp only
  rw [mem_clarkeTangentConeAt_socComplementaritySet_interior_left (by simp [socUnit]),
    mem_clarkeTangentConeAt_socComplementaritySet_interior_right (by simp [socUnit])]
  simp [socUnit, WithLp.ext_iff]

/-- Both zero components give a Clarke direction at the vertex. -/
theorem complementarity_clarke_vertex : (0, 0) ∈ clarkeTangentConeAt Ω (0, 0) :=
  (mem_clarkeTangentConeAt_socComplementaritySet_zero _ _).mpr ⟨rfl, rfl⟩

/-- The positive scalar axis is contingent but not Clarke tangent at the vertex. -/
theorem complementarity_clarke_vertex_excludes_axis :
    (U, 0) ∈ posTangentConeAt Ω (0, 0) ∧ (U, 0) ∉ clarkeTangentConeAt Ω (0, 0) := by
  have h : ((0 : V), 0) ∈ Ω := by simp [socComplementaritySet]
  rw [clarkeTangentConeAt_socComplementaritySet h]
  change (U, 0) ∈ posTangentConeAt Ω (0, 0) ∧
    ¬ ((U, 0) ∈ posTangentConeAt Ω (0, 0) ∧ (-U, -0) ∈ posTangentConeAt Ω (0, 0))
  simp only [mem_posTangentConeAt_socComplementaritySet_zero]
  simp [socComplementaritySet, socUnit]

/-- Transverse motion along either single boundary is Clarke tangent. -/
theorem complementarity_clarke_transverse :
    (D, 0) ∈ clarkeTangentConeAt Ω (X, 0) ∧ (0, D) ∈ clarkeTangentConeAt Ω (0, X) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_clarkeTangentConeAt_socComplementaritySet_left hx (by simp),
    mem_clarkeTangentConeAt_socComplementaritySet_right hx (by simp)]
  norm_num [socReflect, WithLp.prod_inner_apply]

/-- An inward move is a contingent direction only. -/
theorem complementarity_clarke_excludes_inward :
    (U, 0) ∈ posTangentConeAt Ω (X, 0) ∧ (U, 0) ∉ clarkeTangentConeAt Ω (X, 0) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_socComplementaritySet_left hx (by simp),
    mem_posTangentConeAt_soc_boundary hx (by simp),
    mem_clarkeTangentConeAt_socComplementaritySet_left hx (by simp)]
  norm_num [socReflect, socUnit, WithLp.prod_inner_apply]

/-- The reflected ray gives the other branch excluded by Clarke tangency. -/
theorem complementarity_clarke_excludes_ray :
    (D, Y) ∈ posTangentConeAt Ω (X, 0) ∧ (D, Y) ∉ clarkeTangentConeAt Ω (X, 0) := by
  have hx : (X).fst = ‖(X).snd‖ := by norm_num [WithLp.prod_norm_eq_of_L2]
  rw [mem_posTangentConeAt_socComplementaritySet_left hx (by simp),
    mem_clarkeTangentConeAt_socComplementaritySet_left hx (by simp)]
  refine ⟨Or.inr ⟨?_, 1, one_pos.le, ?_⟩, ?_⟩
  · norm_num [socReflect, WithLp.prod_inner_apply]
  · simp [socReflect, WithLp.ext_iff]
  · simp [WithLp.ext_iff]

/-- At two nonzero points the transverse velocities are coupled. -/
theorem complementarity_clarke_coupled :
    (D, -D) ∈ clarkeTangentConeAt Ω (X, Y) ∧ (D, D) ∉ clarkeTangentConeAt Ω (X, Y) := by
  have hxy : (X, Y) ∈ Ω := by
    norm_num [socComplementaritySet, WithLp.prod_norm_eq_of_L2, WithLp.prod_inner_apply]
  rw [mem_clarkeTangentConeAt_socComplementaritySet_both hxy (by simp) (by simp),
    mem_clarkeTangentConeAt_socComplementaritySet_both hxy (by simp) (by simp)]
  constructor
  · refine ⟨?_, ?_, 0, ?_⟩ <;> norm_num [WithLp.prod_inner_apply, socReflect, WithLp.ext_iff]
  · rintro ⟨_, _, c, hc⟩
    have h := congrArg (fun z : V => z.snd.snd) hc
    norm_num [socReflect] at h

end ComplementarityRegularTangent

end Optimlib.Examples

#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_swap
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_interior_left
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_interior_right
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_both
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_left
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_right
#print axioms Optimlib.mem_clarkeTangentConeAt_socComplementaritySet_zero
#print axioms Optimlib.clarkeTangentConeAt_socComplementaritySet
#print axioms Optimlib.add_mem_posTangentConeAt_of_mem_clarkeTangentConeAt
#print axioms Optimlib.Examples.complementarity_clarke_interior_axes
#print axioms Optimlib.Examples.complementarity_clarke_vertex
#print axioms Optimlib.Examples.complementarity_clarke_vertex_excludes_axis
#print axioms Optimlib.Examples.complementarity_clarke_transverse
#print axioms Optimlib.Examples.complementarity_clarke_excludes_inward
#print axioms Optimlib.Examples.complementarity_clarke_excludes_ray
#print axioms Optimlib.Examples.complementarity_clarke_coupled
