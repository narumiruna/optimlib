/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# The optimal face and the assignment gap

Use the Euclidean norm on the four entries (the Frobenius norm of the
matrix). The fifth row repeats the first; the marginal equations are not
assumed independent.
-/

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.IntegratedAssignmentBound

local notation "D" => Fin 2 × Fin 2
local notation "E" => EuclideanSpace ℝ D
local notation "Y" => EuclideanSpace ℝ (Fin 5)

noncomputable def A : E →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => !₂[x (0,0) + x (0,1), x (1,0) + x (1,1),
      x (0,0) + x (1,0), x (0,1) + x (1,1), x (0,0) + x (0,1)]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp [add_add_add_comm]
    map_smul' := by
      intro r x
      ext i
      fin_cases i <;> simp [mul_add]
  }

noncomputable def b : Y := !₂[1, 1, 1, 1, 1]
noncomputable def c : E := WithLp.toLp 2 fun ij => !![4, 1; 2, 5] ij.1 ij.2
noncomputable def plan (θ : ℝ) : E :=
  WithLp.toLp 2 fun ij => if ij.1 = ij.2 then θ else 1 - θ

theorem marginals (x : E) :
    A x = b ↔ x (0,0) + x (0,1) = 1 ∧ x (1,0) + x (1,1) = 1 ∧
      x (0,0) + x (1,0) = 1 ∧ x (0,1) + x (1,1) = 1 := by
  constructor
  · intro h
    exact ⟨congrArg (fun z : Y => z 0) h, congrArg (fun z : Y => z 1) h,
      congrArg (fun z : Y => z 2) h, congrArg (fun z : Y => z 3) h⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    ext i
    fin_cases i <;> simp [A, b, h₀, h₁, h₂, h₃]

theorem feasible {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) : plan θ ∈ lpFeasible A b := by
  rw [mem_lpFeasible_iff, marginals]
  constructor
  · simp [plan]
  · intro ij
    change (0 : ℝ) ≤ if ij.1 = ij.2 then θ else 1 - θ
    split
    · exact hθ.1
    · exact sub_nonneg.mpr hθ.2

theorem parametrize {x : E} (hx : x ∈ lpFeasible A b) :
    ∃ θ ∈ Set.Icc (0 : ℝ) 1, x = plan θ := by
  obtain ⟨hm, hn⟩ := mem_lpFeasible_iff.mp hx
  obtain ⟨h₀, _, h₂, h₃⟩ := (marginals x).mp hm
  have h : 0 ≤ x (0,1) := hn (0,1)
  refine ⟨x (0,0), ⟨hn (0,0), by linarith⟩, ?_⟩
  ext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> norm_num [plan] <;> linarith

theorem cost (θ : ℝ) : ⟪c, plan θ⟫ = 3 + 6 * θ := by
  norm_num [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, c, plan]
  ring

theorem optimum : plan 0 ∈ minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) := by
  refine ⟨feasible ⟨le_rfl, zero_le_one⟩, ?_⟩
  intro x hx
  obtain ⟨θ, hθ, rfl⟩ := parametrize hx
  simpa [cost] using mul_nonneg (show (0 : ℝ) ≤ 6 by norm_num) hθ.1

theorem value : optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) = ((3 : ℝ) : EReal) := by
  simpa [cost] using (mem_minimizers_iff_optimalValue.mp optimum).2

theorem face : minimizers (fun x => ⟪c, x⟫) (lpFeasible A b) = {plan 0} := by
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨optimum, ?_⟩
  intro x hx
  have h : ⟪c, x⟫ ≤ ⟪c, plan 0⟫ := hx.2 optimum.1
  obtain ⟨θ, hθ, rfl⟩ := parametrize hx.1
  rw [cost, cost] at h
  rw [show θ = 0 by linarith [hθ.1]]

theorem hoffman :
    Mixed.polyhedron (lpCostRows c) (lpCostBound D 3) A b = {plan 0} ∧
    ∃ H : ℝ, 0 < H ∧ ∀ x ∈ lpFeasible A b,
      Metric.infDist x {plan 0} ≤ H * (⟪c, x⟫ - 3) := by
  rw [← lp_minimizers_eq_polyhedron value, face]
  obtain ⟨H, hH, h⟩ := exists_lp_infDist_le_gap A c
  exact ⟨rfl, H, hH, fun x hx => by simpa only [face] using h b 3 value x hx⟩

theorem distance_gap {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Metric.infDist (plan θ) (minimizers (fun x => ⟪c, x⟫) (lpFeasible A b)) = 2 * θ ∧
      ⟪c, plan θ⟫ - 3 = 6 * θ := by
  rw [face, Metric.infDist_singleton, dist_eq_norm, cost]
  constructor
  · rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) hθ.1),
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
    norm_num [plan, Fin.sum_univ_two]
    ring
  · ring

open IntegerPolyhedron

theorem assignment : lpFeasible A b = assignmentFeasible Set.univ := by
  ext x
  rw [mem_lpFeasible_iff, marginals, mem_assignmentFeasible_univ_iff]
  simp only [Fin.forall_fin_two, Fin.sum_univ_two]
  tauto

theorem integral : Integral (lpFeasible A b) := by
  rw [assignment]
  exact integral_assignmentFeasible _

theorem fractional :
    plan (1 / 2) ∈ lpFeasible A b ∧ plan (1 / 2) ∉ Set.range ι ∧
      Metric.infDist (plan (1 / 2)) {plan 0} = 1 ∧ ⟪c, plan (1 / 2)⟫ - 3 = 3 := by
  have h : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  refine ⟨feasible h, ?_, ?_⟩
  · rintro ⟨z, hz⟩
    have hv := congrArg (fun y : E => y (0, 0)) hz
    change (z (0,0) : ℝ) = (1 / 2 : ℝ) at hv
    have h₂ : 2 * z (0,0) = 1 := by
      exact_mod_cast (show 2 * (z (0,0) : ℝ) = 1 by linarith)
    omega
  · have he := distance_gap h
    norm_num [face] at he ⊢
    exact he

/-- The marginal system may have redundant equations; integrality concerns
the feasible set, not a particular row representation. -/
theorem no_gap :
    optimalValue (fun x => ⟪c, x⟫) (lpFeasible A b) =
      optimalValue (fun z => ⟪c, ι z⟫) (Z (lpFeasible A b)) ∧
    optimalValue (fun z => ⟪c, ι z⟫) (Z (lpFeasible A b)) = ((3 : ℝ) : EReal) := by
  have h := optimalValue_eq_integer_of_integral integral c
  exact ⟨h, h.symm.trans value⟩

open scoped Matrix.Norms.Frobenius

/-- Flattening the four entries preserves the Frobenius distance. -/
theorem frobenius (x y : E) :
    ‖(Matrix.of fun i j : Fin 2 => x (i, j) - y (i, j))‖ = dist x y := by
  simp only [dist_eq_norm, Matrix.frobenius_norm_def, PiLp.norm_eq_of_L2,
    Real.sqrt_eq_rpow, Fintype.sum_prod_type, Matrix.of_apply, PiLp.sub_apply, Real.rpow_two]

theorem frobenius_distance {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ‖(Matrix.of fun i j : Fin 2 => plan θ (i, j) - plan 0 (i, j))‖ = 2 * θ := by
  rw [frobenius]
  simpa only [face, Metric.infDist_singleton] using (distance_gap hθ).1

end Optimlib.Examples.IntegratedAssignmentBound

#print axioms Optimlib.Examples.IntegratedAssignmentBound.A
#print axioms Optimlib.Examples.IntegratedAssignmentBound.b
#print axioms Optimlib.Examples.IntegratedAssignmentBound.c
#print axioms Optimlib.Examples.IntegratedAssignmentBound.plan
#print axioms Optimlib.Examples.IntegratedAssignmentBound.marginals
#print axioms Optimlib.Examples.IntegratedAssignmentBound.feasible
#print axioms Optimlib.Examples.IntegratedAssignmentBound.parametrize
#print axioms Optimlib.Examples.IntegratedAssignmentBound.cost
#print axioms Optimlib.Examples.IntegratedAssignmentBound.optimum
#print axioms Optimlib.Examples.IntegratedAssignmentBound.value
#print axioms Optimlib.Examples.IntegratedAssignmentBound.face
#print axioms Optimlib.Examples.IntegratedAssignmentBound.hoffman
#print axioms Optimlib.Examples.IntegratedAssignmentBound.distance_gap
#print axioms Optimlib.Examples.IntegratedAssignmentBound.assignment
#print axioms Optimlib.Examples.IntegratedAssignmentBound.integral
#print axioms Optimlib.Examples.IntegratedAssignmentBound.fractional
#print axioms Optimlib.Examples.IntegratedAssignmentBound.no_gap
#print axioms Optimlib.Examples.IntegratedAssignmentBound.frobenius
#print axioms Optimlib.Examples.IntegratedAssignmentBound.frobenius_distance
