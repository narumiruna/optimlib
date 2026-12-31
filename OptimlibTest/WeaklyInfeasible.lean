import Optimlib

set_option autoImplicit false

open Filter Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib.Examples.WeaklyInfeasible

local notation "S" => SymmetricMatrix (Fin 2)
local notation "Y" => EuclideanSpace ℝ (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 2)

def A : S →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => !₂[X.toMatrix 0 0, X.toMatrix 0 1]
    map_add' := by
      intro X Z
      ext i
      fin_cases i <;> rfl
    map_smul' := by
      intro a X
      ext i
      fin_cases i <;> rfl }

def b : Y := !₂[0, 1]

theorem rhs_not_mem_image : b ∉ A '' (K : Set S) := by
  rintro ⟨X, hX, he⟩
  have h₀ : X.toMatrix 0 0 = 0 := congrArg (fun y : Y => y 0) he
  have h₁ : X.toMatrix 0 1 = 1 := congrArg (fun y : Y => y 1) he
  have hd := ((mem_positiveSemidefiniteCone X).mp hX).det_nonneg
  norm_num [Matrix.det_fin_two, X.isSymm.apply 0 1, h₀, h₁] at hd

theorem infeasible : conicFeasible K A b = ∅ := by
  exact eq_empty_of_forall_notMem fun X hX => rhs_not_mem_image ⟨X, hX.2, hX.1⟩

def path (t : ℝ) : S := SymmetricMatrix.ofMatrix !![t, 1; 1, t⁻¹] (by
  ext i j
  fin_cases i <;> fin_cases j <;> simp)

theorem path_mem {t : ℝ} (ht : 0 < t) : path t ∈ K := by
  let v : Fin 2 → ℝ := ![t, 1]
  have h : (path t).toMatrix = t⁻¹ • Matrix.vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [v, ht.ne'] <;> rfl
  rw [mem_positiveSemidefiniteCone, h]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (inv_pos.mpr ht).le

theorem path_image (t : ℝ) : A (path t) = !₂[t, 1] := rfl

theorem path_tendsto : Tendsto (fun t => A (path t)) (𝓝[>] (0 : ℝ)) (𝓝 b) := by
  have hc : Continuous (fun t : ℝ => (!₂[t, 1] : Y)) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id
    · exact continuous_const
  exact hc.continuousWithinAt

theorem rhs_mem_closure : b ∈ closure (A '' (K : Set S)) := by
  refine mem_closure_of_tendsto path_tendsto ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact ⟨path t, path_mem ht, rfl⟩

theorem primal_margin_zero : sdpPrimalMargin A b = 0 := by
  refine le_antisymm (sdpPrimalMargin_nonpos_of_mem_closure rhs_mem_closure) ?_
  exact le_of_not_gt fun h => (conicFeasible_nonempty_of_sdpPrimalMargin_neg h).ne_empty infeasible

theorem no_strict_certificate :
    ¬ ∃ y, A.adjoint y ∈ ProperCone.innerDual (K : Set S) ∧ ⟪b, y⟫ < 0 := by
  rintro ⟨y, hy, h⟩
  exact h.not_ge ((ProperCone.relative_hyperplane_separation (C := K) (f := A) (b := b)).mp
    rhs_mem_closure y hy)

theorem all_undecodable {X : S} {y : Y} {τ : ℝ}
    (h : IsHomogeneousSolution K A b 0 X y τ) :
    τ = 0 ∧ ⟪b, y⟫ - ⟪(0 : S), X⟫ = 0 := by
  obtain ⟨hX, hτ, hy, he, hκ⟩ := h
  constructor
  · by_contra hτ'
    refine rhs_not_mem_image ⟨τ⁻¹ • X, (K).smul_mem hX (inv_nonneg.mpr hτ), ?_⟩
    rw [map_smul, he, inv_smul_smul₀ hτ']
  · refine le_antisymm (le_of_not_gt fun hpos => no_strict_certificate ⟨-y, ?_, ?_⟩) hκ
    · simpa only [smul_zero, zero_sub, map_neg] using hy
    · simpa using hpos

def ray : S := SymmetricMatrix.ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1])

theorem nonzero_undecodable :
    ray ≠ 0 ∧ IsHomogeneousSolution K A b 0 ray 0 0 ∧
      ⟪b, (0 : Y)⟫ - ⟪(0 : S), ray⟫ = 0 := by
  have he : A ray = 0 := by
    ext i
    fin_cases i <;> norm_num [A, ray]
  refine ⟨?_, ?_, by simp⟩
  · intro h
    have h₁ := congrArg (fun X : S => X.toMatrix 1 1) h
    norm_num [ray] at h₁
  · rw [IsHomogeneousSolution, he]
    simp [ray, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]

theorem feasible_lp_zero :
    let C := nonnegOrthant (Fin 1)
    let I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let u : EuclideanSpace ℝ (Fin 1) := !₂[1]
    u ∈ conicFeasible C I u ∧ u ∈ conicDualFeasible C I u ∧
      IsHomogeneousSolution C I u u 0 0 0 ∧ ⟪u, 0⟫ - ⟪u, 0⟫ = 0 := by
  intro C I u
  refine ⟨⟨rfl, ?_⟩, ?_, isHomogeneousSolution_zero _ _ _ _, sub_self _⟩
  · apply (mem_nonnegOrthant _).mpr
    intro i
    fin_cases i
    exact zero_le_one
  · simp [conicDualFeasible, I]

end Optimlib.Examples.WeaklyInfeasible

#print axioms Optimlib.Examples.WeaklyInfeasible.rhs_not_mem_image
#print axioms Optimlib.Examples.WeaklyInfeasible.infeasible
#print axioms Optimlib.Examples.WeaklyInfeasible.path_mem
#print axioms Optimlib.Examples.WeaklyInfeasible.path_image
#print axioms Optimlib.Examples.WeaklyInfeasible.path_tendsto
#print axioms Optimlib.Examples.WeaklyInfeasible.rhs_mem_closure
#print axioms Optimlib.Examples.WeaklyInfeasible.primal_margin_zero
#print axioms Optimlib.Examples.WeaklyInfeasible.no_strict_certificate
#print axioms Optimlib.Examples.WeaklyInfeasible.all_undecodable
#print axioms Optimlib.Examples.WeaklyInfeasible.nonzero_undecodable
#print axioms Optimlib.Examples.WeaklyInfeasible.feasible_lp_zero
