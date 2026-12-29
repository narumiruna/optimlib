/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

noncomputable section

namespace Optimlib.Examples

local notation "Line" => EuclideanSpace ℝ (Fin 1)

/-- On a single scalar block both quantifier orders hold for the identity. -/
theorem uniformBlockP_single : UniformFixedBlockP (id : Line → Line) 1 2 ∧
    UniformBlockP (id : Line → Line) 1 2 :=
  ⟨uniformFixedBlockP_id, uniformFixedBlockP_id.uniformBlockP⟩

/-- With exponent one, the identity fails at distance `1/2`. -/
theorem not_uniformBlockP_id_one : ¬ UniformBlockP (id : Line → Line) 1 1 := by
  intro h
  obtain ⟨i, hi⟩ := h (EuclideanSpace.single 0 (1 / 2)) 0
  rw [Subsingleton.elim i 0] at hi
  norm_num [EuclideanSpace.single, PiLp.norm_single, real_inner_self_eq_norm_sq] at hi

/-- A constant map fails the inequality even in one dimension. -/
theorem not_uniformBlockP_const (c : Line) : ¬ UniformBlockP (fun _ : Line => c) 1 2 := by
  intro h
  obtain ⟨i, hi⟩ := h (EuclideanSpace.single 0 1) 0
  norm_num [EuclideanSpace.single, PiLp.norm_single] at hi

/-- Two different block types: a line and a plane. -/
def linePlaneBlock : Bool → Type
  | false => ℝ
  | true => EuclideanSpace ℝ (Fin 2)

local instance : ∀ i, NormedAddCommGroup (linePlaneBlock i)
  | false => inferInstanceAs (NormedAddCommGroup ℝ)
  | true => inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 2)))

local instance : ∀ i, InnerProductSpace ℝ (linePlaneBlock i)
  | false => inferInstanceAs (InnerProductSpace ℝ ℝ)
  | true => inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 2)))

local instance : ∀ i, Nontrivial (linePlaneBlock i)
  | false => inferInstanceAs (Nontrivial ℝ)
  | true => inferInstanceAs (Nontrivial (EuclideanSpace ℝ (Fin 2)))

local notation "LinePlane" => PiLp 2 linePlaneBlock

/-- With two blocks the identity admits a pair-dependent witness. -/
theorem uniformBlockP_line_plane : UniformBlockP (id : LinePlane → LinePlane) (1 / 2) 2 := by
  simpa [one_div] using uniformBlockP_id (H := linePlaneBlock)

/-- No map on these two blocks admits a fixed witness. -/
theorem not_uniformFixedBlockP_line_plane (F : LinePlane → LinePlane) :
    ¬ UniformFixedBlockP F (1 / 2) 2 :=
  not_uniformFixedBlockP F (by norm_num) (by norm_num)

end Optimlib.Examples

#print axioms Optimlib.UniformBlockP
#print axioms Optimlib.UniformFixedBlockP
#print axioms Optimlib.UniformFixedBlockP.uniformBlockP
#print axioms Optimlib.not_uniformFixedBlockP
#print axioms Optimlib.uniformBlockP_id
#print axioms Optimlib.uniformFixedBlockP_id
#print axioms Optimlib.Examples.uniformBlockP_single
#print axioms Optimlib.Examples.not_uniformBlockP_id_one
#print axioms Optimlib.Examples.not_uniformBlockP_const
#print axioms Optimlib.Examples.linePlaneBlock
#print axioms Optimlib.Examples.uniformBlockP_line_plane
#print axioms Optimlib.Examples.not_uniformFixedBlockP_line_plane
