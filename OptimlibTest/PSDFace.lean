/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# PSD coordinates and a slice that requires two certified reductions

Indices in matrix formulas start at one. Lean uses `Fin` indices starting at zero.
-/

set_option autoImplicit false

open scoped Matrix RealInnerProductSpace

namespace Optimlib.Examples.PSDFace

open SymmetricMatrix

/-- A frame with no columns is orthonormal and encodes exactly the zero face. -/
theorem empty_columns :
    let U := (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id (Fin.elim0 : Fin 0 → Fin 2)
    Uᵀ * U = 1 ∧
      psdLift U '' (positiveSemidefiniteCone (Fin 0) : Set (SymmetricMatrix (Fin 0))) = {0} := by
  intro U
  refine ⟨?_, ?_⟩
  · ext i j
    exact Fin.elim0 i
  · ext X
    constructor
    · rintro ⟨Z, -, rfl⟩
      exact psdLift_eq_zero_of_isEmpty U Z
    · rintro rfl
      exact ⟨0, (positiveSemidefiniteCone _).zero_mem, map_zero _⟩

/-- The first two coordinate vectors give a reversible lift even for a nondiagonal input. -/
theorem coordinate_lift :
    let U : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
    let Z := ofMatrix _ (Matrix.posSemidef_vecMulVec_self_star ![(1 : ℝ), -1]).isHermitian
    psdLift U Z ∈ positiveSemidefiniteCone (Fin 3) ∧
      (psdLift U Z).toMatrix 0 1 = -1 ∧ psdCompress U (psdLift U Z) = Z := by
  intro U Z
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
  refine ⟨psdLift_mem U (Matrix.posSemidef_vecMulVec_self_star _), ?_, psdCompress_psdLift hU Z⟩
  norm_num [U, Z, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two, Matrix.vecHead]

/-- A tilted rank-one face contains a matrix with a nonzero off-diagonal entry.
It is a proper face, recovered from its generating point and not a coordinate face. -/
theorem tilted_face :
    let U : Matrix (Fin 2) (Fin 1) ℝ := !![3/5; 4/5]
    let X := psdLift U 1
    let F := minimalFace (positiveSemidefiniteCone (Fin 2)) {X}
    X.toMatrix 0 1 = 12/25 ∧ X ∈ F ∧ 1 ∉ F ∧
      F = psdLift U '' (positiveSemidefiniteCone (Fin 1) : Set (SymmetricMatrix (Fin 1))) := by
  intro U X F
  have hU : Uᵀ * U = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [U, Matrix.mul_apply, Fin.sum_univ_two]
  have he : F = psdLift U '' (positiveSemidefiniteCone (Fin 1) : Set (SymmetricMatrix (Fin 1))) :=
    (psdLift_image_eq_minimalFace hU (Z := 1) Matrix.PosDef.one).symm
  refine ⟨?_, subset_minimalFace _ _ (Set.mem_singleton_self X), ?_, he⟩
  · norm_num [X, U, Matrix.mul_apply]
  · rw [he, psdLift_image hU, Set.mem_ofPred_eq, range_mulVecLin_le_iff_projector_mul hU]
    intro h
    have heq := congrArg (fun M => M 0 0) h.2
    norm_num [U, Matrix.mul_apply, Matrix.vecHead, Function.swap] at heq

/-- Without column normalization compression need not invert the lift. -/
theorem unnormalized_frame :
    let U : Matrix (Fin 1) (Fin 1) ℝ := !![2]
    psdCompress U (psdLift U 1) ≠ 1 ∧ 1 - psdLift U 1 ∉ positiveSemidefiniteCone (Fin 1) := by
  intro U
  constructor
  · intro h
    have h₀ := congrArg (fun X => X.toMatrix 0 0) h
    norm_num [U, Matrix.mul_apply, Matrix.vecHead, Function.swap] at h₀
  · intro h
    have h₀ := ((mem_positiveSemidefiniteCone _).mp h).diag_nonneg (i := 0)
    norm_num [U, Matrix.mul_apply, Matrix.vecHead, Function.swap] at h₀

local notation "S" => SymmetricMatrix (Fin 3)
local notation "Y" => EuclideanSpace ℝ (Fin 2)
local notation "K" => positiveSemidefiniteCone (Fin 3)
local notation "e₁" => (!₂[1, 0] : Y)
local notation "e₂" => (!₂[0, 1] : Y)
local notation "E₁₁" => (ofMatrix _ (Matrix.isHermitian_diagonal ![(1 : ℝ), 0, 0]))
local notation "E₂₂" => (ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1, 0]))
local notation "E₃₃" => (ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 0, 1]))

/-- The two equations are `X₁₁ = 0` and `X₂₂ + 2 X₁₃ = 0`. -/
noncomputable def equations : S →L[ℝ] Y :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => !₂[X.toMatrix 0 0, X.toMatrix 1 1 + 2 * X.toMatrix 0 2]
    map_add' := by
      intro X Z
      ext i
      fin_cases i <;> simp
      ring
    map_smul' := by
      intro a X
      ext i
      fin_cases i <;> simp
      ring }

/-- The second normal has two symmetric off-diagonal entries. -/
noncomputable def coupled : S := ofMatrix !![0, 0, 1; 0, 1, 0; 1, 0, 0] (by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl)

theorem equations_apply (X : S) :
    equations X = !₂[X.toMatrix 0 0, X.toMatrix 1 1 + 2 * X.toMatrix 0 2] := rfl

theorem pairing (y : Y) (X : S) :
    ⟪equations.adjoint y, X⟫ = y 0 * X.toMatrix 0 0 +
      y 1 * (X.toMatrix 1 1 + 2 * X.toMatrix 0 2) := by
  rw [ContinuousLinearMap.adjoint_inner_left, equations_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

/-- The equation adjoint sends the coordinate multipliers to `E₁₁` and `E₂₂ + E₁₃ + E₃₁`. -/
theorem adjoint_equations (y : Y) : equations.adjoint y = y 0 • E₁₁ + y 1 • coupled := by
  refine ext_inner_right ℝ fun X => ?_
  have h₂ : ⟪coupled, X⟫ = X.toMatrix 1 1 + 2 * X.toMatrix 0 2 := by
    simp [inner_eq_trace, coupled, Matrix.trace, Matrix.vecMul_apply, dotProduct,
      Fin.sum_univ_three, X.isSymm.apply 0 2]
    ring
  rw [pairing, inner_add_left, real_inner_smul_left, real_inner_smul_left, h₂]
  simp [inner_eq_trace, Matrix.trace, Fin.sum_univ_three]

local notation "F₁" => supportFace K (equations.adjoint e₁)
local notation "F₂" => supportFace F₁ (equations.adjoint e₂)

/-- The first equation is nonnegative on the whole PSD cone and positive at the identity. -/
theorem first_certificate : FacialCertificate K equations 0 e₁ := by
  refine ⟨?_, inner_zero_left _, 1, Matrix.PosSemidef.one, ?_⟩
  · rw [innerDual_positiveSemidefiniteCone, adjoint_equations]
    norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]
  · simp [pairing]

theorem mem_first {X : S} : X ∈ F₁ ↔ X.toMatrix.PosSemidef ∧ X.toMatrix 0 0 = 0 := by
  simp [mem_supportFace, pairing]

/-- On the first face the off-diagonal term vanishes. -/
theorem second_pairing {X : S} (hX : X ∈ F₁) : ⟪equations.adjoint e₂, X⟫ = X.toMatrix 1 1 := by
  obtain ⟨hp, hz⟩ := mem_first.mp hX
  have h := psd_apply_eq_zero_of_diag_eq_zero hp hz 2
  rw [X.isSymm.apply 0 2] at h
  simp [pairing, h]

theorem middle_mem : E₂₂ ∈ F₁ := by
  norm_num [mem_first, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]

/-- The second equation is nonnegative on the first face and positive at `E₂₂`. -/
theorem second_certificate : FacialCertificate F₁ equations 0 e₂ := by
  refine ⟨ProperCone.mem_innerDual.mpr ?_, inner_zero_left _, E₂₂, middle_mem, ?_⟩
  · intro X hX
    rw [real_inner_comm, second_pairing hX]
    exact (mem_first.mp hX).1.diag_nonneg
  · rw [second_pairing middle_mem]
    norm_num

/-- Both cuts are proper and use multipliers of the original equations. -/
theorem two_steps : FacialChain equations 0 K [e₁, e₂] F₂ :=
  .cons first_certificate (.cons second_certificate (.nil _))

/-- Two zero diagonal entries in a PSD matrix leave only the final diagonal ray. -/
theorem final_ray : (F₂ : Set S) = {X | ∃ t : ℝ, 0 ≤ t ∧ X = t • E₃₃} := by
  ext X
  constructor
  · intro hX
    obtain ⟨h₁, h₂⟩ := mem_supportFace.mp hX
    rw [second_pairing h₁] at h₂
    obtain ⟨hp, h₀⟩ := mem_first.mp h₁
    have hz₀ := psd_apply_eq_zero_of_diag_eq_zero hp h₀
    have hz₁ := psd_apply_eq_zero_of_diag_eq_zero hp h₂
    refine ⟨X.toMatrix 2 2, hp.diag_nonneg, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hz₀, hz₁, X.isSymm.apply 2 0, X.isSymm.apply 2 1]
  · rintro ⟨t, ht, rfl⟩
    apply (F₂).smul_mem _ ht
    norm_num [mem_supportFace, pairing, Matrix.posSemidef_diagonal_iff, Fin.forall_fin_succ]

/-- Every point of the last face satisfies both equations, so the chain terminates. -/
theorem terminal : RelativeSlater F₂ equations 0 := by
  obtain ⟨X, hX⟩ := Set.Nonempty.intrinsicInterior (F₂).convex (F₂).nonempty
  refine relativeSlater_iff.mpr ⟨X, hX, ?_⟩
  have hx := intrinsicInterior_subset hX
  rw [final_ray] at hx
  obtain ⟨t, -, rfl⟩ := hx
  rw [map_smul]
  have he : equations E₃₃ = 0 := by
    rw [equations_apply]
    ext i
    fin_cases i <;> norm_num
  rw [he, smul_zero]

/-- The final ray is the minimal face of the original feasible set. -/
theorem minimal_ray : minimalFace K (conicFeasible K equations 0) =
    {X | ∃ t : ℝ, 0 ≤ t ∧ X = t • E₃₃} := by
  rw [← two_steps.eq_minimalFace terminal, final_ray]

/-- Any valid first multiplier has zero second component: the third diagonal entry of
its PSD normal vanishes, so the `(1,3)` entry must vanish too. -/
theorem first_multiplier {y : Y} (hy : FacialCertificate K equations 0 y) : y 1 = 0 := by
  have hp := hy.1
  rw [innerDual_positiveSemidefiniteCone, mem_positiveSemidefiniteCone, adjoint_equations] at hp
  have hz := psd_apply_eq_zero_of_diag_eq_zero hp (i := 2) (by simp [coupled]) 0
  simpa [coupled] using hz

/-- A legal first cut never removes the middle coordinate projection. -/
theorem middle_survives {F : ProperCone ℝ S} {y : Y} (h : FacialChain equations 0 K [y] F) :
    E₂₂ ∈ F := by
  cases h with
  | cons hy hs =>
    cases hs
    exact mem_supportFace.mpr ⟨(mem_supportFace.mp middle_mem).1,
      by simp [pairing, first_multiplier hy]⟩

/-- The ray is exposed as a PSD face, but no one-step chain using the equations reaches it. -/
theorem no_one_step : IsExposed ℝ (K : Set S) (F₂ : Set S) ∧
    ¬ ∃ y, FacialChain equations 0 K [y] F₂ := by
  refine ⟨two_steps.isConeFace.isExposed_psd (F₂).nonempty, ?_⟩
  rintro ⟨y, hy⟩
  have h := (mem_supportFace.mp (middle_survives hy)).2
  rw [second_pairing middle_mem] at h
  norm_num at h

/-- No choice of a different endpoint gives a terminal chain of length one. -/
theorem no_terminal_step :
    ¬ ∃ (y : Y) (F : ProperCone ℝ S), FacialChain equations 0 K [y] F ∧
      RelativeSlater F equations 0 := by
  rintro ⟨y, F, h, hs⟩
  have he : F = F₂ :=
    SetLike.coe_injective ((h.eq_minimalFace hs).trans (two_steps.eq_minimalFace terminal).symm)
  exact no_one_step.2 ⟨y, he ▸ h⟩

end Optimlib.Examples.PSDFace

#print axioms Optimlib.psdLift
#print axioms Optimlib.psdCompress
#print axioms Optimlib.toMatrix_psdLift
#print axioms Optimlib.toMatrix_psdCompress
#print axioms Optimlib.adjoint_psdLift
#print axioms Optimlib.adjoint_psdCompress
#print axioms Optimlib.psdLift_mem
#print axioms Optimlib.psdCompress_mem
#print axioms Optimlib.psd_apply_eq_zero_of_diag_eq_zero
#print axioms Optimlib.psdLift_eq_zero_of_isEmpty
#print axioms Optimlib.psdLift_psdCompress
#print axioms Optimlib.psdCompress_psdLift
#print axioms Optimlib.range_mulVecLin_le_iff_projector_mul
#print axioms Optimlib.psdLift_image

#print axioms Optimlib.one_sub_psdLift_one_mem
#print axioms Optimlib.psdLift_image_eq_supportFace
#print axioms Optimlib.psdLift_image_isExposed
#print axioms Optimlib.psdLift_image_isConeFace
#print axioms Optimlib.psdLift_image_eq_minimalFace
#print axioms Optimlib.exists_psdCompress_posDef
#print axioms Optimlib.IsConeFace.exists_psdLift
#print axioms Optimlib.IsConeFace.isExposed_psd

#print axioms Optimlib.Examples.PSDFace.empty_columns
#print axioms Optimlib.Examples.PSDFace.coordinate_lift
#print axioms Optimlib.Examples.PSDFace.tilted_face
#print axioms Optimlib.Examples.PSDFace.unnormalized_frame
#print axioms Optimlib.Examples.PSDFace.equations
#print axioms Optimlib.Examples.PSDFace.coupled
#print axioms Optimlib.Examples.PSDFace.equations_apply
#print axioms Optimlib.Examples.PSDFace.pairing
#print axioms Optimlib.Examples.PSDFace.adjoint_equations
#print axioms Optimlib.Examples.PSDFace.first_certificate
#print axioms Optimlib.Examples.PSDFace.mem_first
#print axioms Optimlib.Examples.PSDFace.second_pairing
#print axioms Optimlib.Examples.PSDFace.middle_mem
#print axioms Optimlib.Examples.PSDFace.second_certificate
#print axioms Optimlib.Examples.PSDFace.two_steps
#print axioms Optimlib.Examples.PSDFace.final_ray
#print axioms Optimlib.Examples.PSDFace.terminal
#print axioms Optimlib.Examples.PSDFace.minimal_ray
#print axioms Optimlib.Examples.PSDFace.first_multiplier
#print axioms Optimlib.Examples.PSDFace.middle_survives
#print axioms Optimlib.Examples.PSDFace.no_one_step
#print axioms Optimlib.Examples.PSDFace.no_terminal_step
