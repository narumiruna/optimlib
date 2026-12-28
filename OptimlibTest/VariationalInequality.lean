/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples

/-- For a constant field pointing left, every strictly positive step at the right
endpoint projects back to that endpoint. -/
theorem vi_interval_positive_step {t : ℝ} (ht : 0 < t) :
    let S := Set.Icc (0 : ℝ) 1
    let F := fun _ : ℝ => (-1 : ℝ)
    IsVISolution S F 1 ∧
      (existsUnique_nearestPoint (Set.nonempty_Icc.mpr zero_le_one) isClosed_Icc
        (convex_Icc (0 : ℝ) 1) (1 - t • F 1)).choose = 1 := by
  intro S F
  have h : IsVISolution S F 1 := by
    refine ⟨⟨zero_le_one, le_rfl⟩, fun y hy => ?_⟩
    simpa [F] using hy.2
  exact ⟨h, (isVISolution_iff_projection_eq (Set.nonempty_Icc.mpr zero_le_one)
    isClosed_Icc (convex_Icc 0 1) ht F 1).mp h⟩

/-- A zero step fixes the origin of the nonnegative ray, although the VI fails there. -/
theorem vi_zero_step_counterexample :
    let K := ProperCone.nonneg ℝ ℝ
    let F := fun _ : ℝ => (-1 : ℝ)
    coneProjection K (0 - (0 : ℝ) • F 0) = 0 ∧ ¬ IsVISolution (K : Set ℝ) F 0 := by
  intro K F
  constructor
  · rw [← mem_minimizers_iff_coneProjection, mem_minimizers_halfSquaredDist_iff K.convex]
    exact ⟨K.zero_mem, by simp⟩
  · intro h
    have := h.2 1 (show (1 : ℝ) ∈ K by simp [K])
    norm_num [F] at this

/-- The graph of the constant field `1` never meets complementarity for the full line:
its positive dual is the zero cone. -/
theorem vi_full_line_no_solution :
    let K : ProperCone ℝ ℝ := ⊤
    let F := fun _ : ℝ => (1 : ℝ)
    mpecFeasibleSet (fun x => (x, F x)) (coneComplementaritySet K) = ∅ := by
  intro K F
  rw [mpecFeasibleSet_graph_eq]
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  have h := (isVISolution_iff_mem_coneComplementaritySet K F x).mp hx
  have hy : (1 : ℝ) ∈ ProperCone.innerDual Set.univ := h.2.1
  rw [ProperCone.innerDual_univ, ProperCone.mem_bot] at hy
  exact one_ne_zero hy

/-- Disjoint positive coordinates solve the NCP; overlapping ones fail. -/
theorem vi_ncp_coordinates :
    let S := (nonnegOrthant (Fin 2) : Set (EuclideanSpace ℝ (Fin 2)))
    let x : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
    IsVISolution S (fun _ => !₂[0, 4]) x ∧ ¬ IsVISolution S (fun _ => !₂[1, 4]) x := by
  norm_num [isVISolution_nonnegOrthant_iff, Fin.forall_fin_two]

local notation "V" => WithLp 2 (ℝ × ℝ)
local notation "vec" => (WithLp.toLp 2 : ℝ × ℝ → V)

/-- Two opposite boundary rays solve a single-block SOCCP. -/
theorem vi_soc_boundary :
    IsVISolution (secondOrderCone ℝ : Set V) (fun _ => vec (1, -1)) (vec (1, 1)) := by
  rw [isVISolution_secondOrderCone_iff]
  norm_num [socComplementaritySet, WithLp.prod_inner_apply]

/-- Swapping two complementary blocks gives a coupled SOCCP. -/
theorem vi_soc_swap_blocks :
    let K := productCone (fun _ : Fin 2 => secondOrderCone ℝ)
    let x : PiLp 2 (fun _ : Fin 2 => V) := WithLp.toLp 2 ![vec (1, 1), vec (1, -1)]
    let F := fun z : PiLp 2 (fun _ : Fin 2 => V) => WithLp.toLp 2 ![z 1, z 0]
    IsVISolution (K : Set _) F x := by
  intro K x F
  rw [isVISolution_product_secondOrderCone_iff]
  norm_num [Fin.forall_fin_two, x, F, socComplementaritySet, WithLp.prod_inner_apply]

/-- The same SOC complementarity constraint admits both endpoints. Minimizing `t`
selects only zero; minimizing `-t` selects only one. -/
theorem mpec_soc_two_objectives :
    let F := fun t : ℝ => (vec (t, 0), vec (1 - t, 0))
    let S := mpecFeasibleSet F (socComplementaritySet ℝ)
    S = {0, 1} ∧ ¬ Convex ℝ S ∧ minimizers id S = {0} ∧ minimizers (fun t => -t) S = {1} ∧
      minimizers id S ≠ minimizers (fun t => -t) S := by
  intro F S
  have hF (t : ℝ) : F t ∈ socComplementaritySet ℝ ↔ t = 0 ∨ t = 1 := by
    simp [F, socComplementaritySet, WithLp.prod_inner_apply, mul_eq_zero, sub_eq_zero]
    grind only
  have hS : S = {0, 1} := by
    ext t
    exact hF t
  have hn : ¬ Convex ℝ S := by
    rw [hS]
    intro hc
    have hm := hc (x := 0) (y := 1) (by simp) (by simp) (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at hm
  have h₀ : minimizers id S = {0} := by
    ext t
    simp [S, mem_minimizers_mpecFeasibleSet_iff, hF, or_imp, forall_and]
    grind only
  have h₁ : minimizers (fun t => -t) S = {1} := by
    ext t
    simp [S, mem_minimizers_mpecFeasibleSet_iff, hF, or_imp, forall_and]
    grind only
  exact ⟨hS, hn, h₀, h₁, by simp [h₀, h₁]⟩

end Optimlib.Examples

#print axioms Optimlib.IsVISolution
#print axioms Optimlib.isVISolution_iff_mem_minimizers
#print axioms Optimlib.isVISolution_iff_projection_eq
#print axioms Optimlib.isVISolution_iff_coneProjection_eq
#print axioms Optimlib.coneComplementaritySet
#print axioms Optimlib.mem_coneComplementaritySet_iff
#print axioms Optimlib.isVISolution_iff_mem_coneComplementaritySet
#print axioms Optimlib.isVISolution_nonnegOrthant_iff
#print axioms Optimlib.coneComplementaritySet_secondOrderCone
#print axioms Optimlib.isVISolution_secondOrderCone_iff
#print axioms Optimlib.mem_coneComplementaritySet_productCone_iff
#print axioms Optimlib.isVISolution_product_secondOrderCone_iff
#print axioms Optimlib.mpecFeasibleSet
#print axioms Optimlib.mpecFeasibleSet_graph_eq
#print axioms Optimlib.mem_minimizers_mpecFeasibleSet_iff
#print axioms Optimlib.Examples.vi_interval_positive_step
#print axioms Optimlib.Examples.vi_zero_step_counterexample
#print axioms Optimlib.Examples.vi_full_line_no_solution
#print axioms Optimlib.Examples.vi_ncp_coordinates
#print axioms Optimlib.Examples.vi_soc_boundary
#print axioms Optimlib.Examples.vi_soc_swap_blocks
#print axioms Optimlib.Examples.mpec_soc_two_objectives
