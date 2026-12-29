/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# PSD projection at a double positive root and a two-dimensional kernel
-/

set_option autoImplicit false

noncomputable section

open Filter Matrix Topology Optimlib.SymmetricMatrix

namespace Optimlib.Examples.PSDSemismooth

local notation "S" => SymmetricMatrix (Fin 5)
local notation "P" => coneProjection (positiveSemidefiniteCone (Fin 5))

/-- Two repeated positive eigenvalues, two zero eigenvalues, and a negative one. -/
def roots : Fin 5 → ℝ := ![2, 2, 0, 0, -1]

def base : S := ofMatrix _ (isHermitian_diagonal roots)

/-- One step probes the mixed block, the repeated positive block and the kernel. -/
def step : S :=
  ofMatrix !![0, 3, 0, 0, 1; 3, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 2, 0, 0; 1, 0, 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem step_matrix : step.toMatrix =
    !![0, 3, 0, 0, 1; 3, 0, 0, 0, 0; 0, 0, 0, 2, 0; 0, 0, 2, 0, 0; 1, 0, 0, 0, 1] := rfl

def response : S := (1 / 2 : ℝ) • (step + spectralAbsDirectionalDeriv base step)

theorem base_frame : (inFrame 1 base).toMatrix = diagonal roots := by rw [inFrame_one]; rfl

theorem directional_response : HasRightDerivative P base step response :=
  hasRightDerivative_psdProjection base step

/-- All Clarke selections agree across the positive and negative blocks. -/
theorem mixed_coefficient (V : S →L[ℝ] S) (hV : V ∈ clarkeJacobian P base) (H : S) :
    (V H).toMatrix 0 4 = 2 / 3 * H.toMatrix 0 4 := by
  have h := inFrame_clarkeJacobian_psdProjection base_frame hV H 0 4 (by norm_num [roots])
  norm_num [roots, absDD] at h
  exact h

/-- Here the mixed entry is one, so the quotient is exactly `2/3`. The
positive repeated block is unchanged, and the negative block vanishes. -/
theorem response_entries :
    response.toMatrix 0 4 = 2 / 3 ∧ response.toMatrix 0 1 = 3 ∧ response.toMatrix 4 4 = 0 := by
  obtain ⟨V, hV, h⟩ := directional_response.exists_mem_clarkeJacobian
    (stronglySemismoothAt_psdProjection base).lipschitz
  rw [← h, mixed_coefficient V hV]
  have h₁ := inFrame_clarkeJacobian_psdProjection base_frame hV step 0 1 (by norm_num [roots])
  have h₂ := inFrame_clarkeJacobian_psdProjection base_frame hV step 4 4 (by norm_num [roots])
  norm_num [roots, step_matrix, Real.sign] at h₁ h₂ ⊢
  exact ⟨h₁, h₂⟩

abbrev Kernel := {i // roots i = 0}

/-- The off-diagonal perturbation is the difference of two orthogonal rank-one
matrices. Its positive part is the all-ones matrix. -/
theorem kernel_positive_part (i j : Kernel) :
    (coneProjection (positiveSemidefiniteCone Kernel) (kernelCompression roots step)).toMatrix i j =
      1 := by
  let u : Kernel → ℝ := fun _ => 1
  let v : Kernel → ℝ := fun k => if k.val = 2 then 1 else -1
  let A := ofMatrix _ (posSemidef_vecMulVec_self_star u).isHermitian
  let B := ofMatrix _ (posSemidef_vecMulVec_self_star v).isHermitian
  have hk (k : Fin 5) : k ∈ ({2, 3} : Finset (Fin 5)) ↔ roots k = 0 := by
    fin_cases k <;> norm_num [roots]
  have he : kernelCompression roots step = A - B := by
    ext ⟨k, h⟩ ⟨l, g⟩
    have hk' := (hk k).mpr h
    have hl' := (hk l).mpr g
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk' hl'
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl <;>
      norm_num [toMatrix_kernelCompression, step_matrix, A, B, u, v, vecMulVec_apply]
  have hz : star u ⬝ᵥ v = 0 := by
    simp only [dotProduct, Pi.star_apply, star_trivial, u, v, one_mul]
    rw [← Finset.sum_subtype _ hk (fun k => if k = 2 then (1 : ℝ) else -1)]
    norm_num
  have hp : coneProjection (positiveSemidefiniteCone Kernel)
      (kernelCompression roots step) = A := by
    rw [he, coneProjection_sub_eq_iff, innerDual_positiveSemidefiniteCone]
    refine ⟨posSemidef_vecMulVec_self_star u, posSemidef_vecMulVec_self_star v, ?_⟩
    rw [inner_eq_trace, show A.toMatrix = vecMulVec u (star u) from rfl,
      show B.toMatrix = vecMulVec v (star v) from rfl, vecMulVec_mul_vecMulVec, hz, zero_smul]
    simp
  rw [hp]
  simp [A, u, vecMulVec_apply]

/-- Read both the input and output kernel blocks in the original order. -/
theorem kernel_response :
    step.toMatrix.submatrix ![2, 3] ![2, 3] = !![0, 2; 2, 0] ∧
    response.toMatrix.submatrix ![2, 3] ![2, 3] = !![1, 1; 1, 1] := by
  have hd := kernelCompression_spectralAbsDirectionalDeriv base_frame step
  rw [inFrame_one, inFrame_one] at hd
  have he : kernelCompression roots response =
      coneProjection (positiveSemidefiniteCone Kernel) (kernelCompression roots step) := by
    rw [response, map_smul, map_add, hd, spectralAbs_eq_two_smul_posPart_sub,
      coneProjection_positiveSemidefiniteCone_eq_posPart, add_comm, sub_add_cancel, smul_smul]
    norm_num
  have hk (i : Fin 2) : roots (![2, 3] i) = 0 := by fin_cases i <;> norm_num [roots]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [step_matrix]
  · ext i j
    have h := kernel_positive_part ⟨_, hk i⟩ ⟨_, hk j⟩
    rw [← he, toMatrix_kernelCompression, Matrix.submatrix_apply] at h
    rw [Matrix.submatrix_apply, h]
    fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise truncation leaves this diagonal zero, but the true response is one. -/
theorem not_entrywise : response.toMatrix 2 2 ≠ max (step.toMatrix 2 2) 0 := by
  have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 0 0) kernel_response.2
  norm_num at h
  norm_num [h, step_matrix]

/-- Scaling a perturbation by a nonnegative number scales its spectral absolute value. -/
theorem abs_scale (H : S) {t : ℝ} (ht : 0 ≤ t) :
    (t • H).spectralAbs = t • H.spectralAbs := by
  apply (spectralAbs_eq_iff _ _).mpr
  refine ⟨((spectralAbs_eq_iff _ _).mp rfl).1.smul ht, ?_⟩
  rw [toMatrix_smul, toMatrix_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, spectralAbs_mul_self]

/-- At a zero base the remainder vanishes identically for every invertible endpoint. -/
theorem zero_exact (Y : S) (hY : Y.toMatrix.det ≠ 0) :
    Y.spectralAbs - (0 : S).spectralAbs - fderiv ℝ spectralAbs Y (Y - 0) = 0 := by
  have hd : spectralAbsDirectionalDeriv Y Y = Y.spectralAbs := by
    apply tendsto_nhds_unique (tendsto_spectralAbsDirectionalDeriv Y Y)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    have he : Y + t • Y = (1 + t) • Y := by rw [add_smul, one_smul]
    rw [he, abs_scale Y (by positivity), add_smul, one_smul, add_sub_cancel_left,
      inv_smul_smul₀ ht.ne']
  rw [spectralAbs_zero, sub_zero, sub_zero, fderiv_spectralAbs_apply
    ((differentiableAt_spectralAbs_iff_det_ne_zero Y).mpr hY), hd, sub_self]

/-- The full directional map at the vertex is projection itself. -/
theorem zero_direction (H : S) : HasRightDerivative P 0 H (P H) := by
  have hd : spectralAbsDirectionalDeriv 0 H = H.spectralAbs := by
    apply tendsto_nhds_unique (tendsto_spectralAbsDirectionalDeriv 0 H)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    rw [zero_add, abs_scale H ht.le, spectralAbs_zero, sub_zero, inv_smul_smul₀ ht.ne']
  have h := hasRightDerivative_psdProjection 0 H
  rw [hd, spectralAbs_eq_two_smul_posPart_sub, add_comm, sub_add_cancel, smul_smul,
    ← coneProjection_positiveSemidefiniteCone_eq_posPart] at h
  norm_num at h
  exact h

/-- Opposite directions at zero do not give opposite right derivatives. -/
theorem zero_directions : HasRightDerivative P 0 1 1 ∧ HasRightDerivative P 0 (-1) 0 := by
  have hp : P 1 = 1 := by
    have he := coneProjection_sub_eq_iff (positiveSemidefiniteCone (Fin 5)) 1 0
    rw [sub_zero, innerDual_positiveSemidefiniteCone] at he
    exact he.mpr ⟨PosSemidef.one, PosSemidef.zero, by simp⟩
  have hn : P (-1) = 0 := by
    rw [← zero_sub, coneProjection_sub_eq_iff, innerDual_positiveSemidefiniteCone]
    exact ⟨PosSemidef.zero, PosSemidef.one, by simp⟩
  have hp' := zero_direction 1
  have hn' := zero_direction (-1)
  rw [hp] at hp'
  rw [hn] at hn'
  exact ⟨hp', hn'⟩

/-- There is no linear map that simultaneously represents the right derivatives. -/
theorem zero_not_linear : ¬ ∃ L : S →L[ℝ] S, ∀ H, HasRightDerivative P 0 H (L H) := by
  rintro ⟨L, h⟩
  have hp := tendsto_nhds_unique (h 1) zero_directions.1
  have hn := tendsto_nhds_unique (h (-1)) zero_directions.2
  rw [map_neg, hp] at hn
  have e := congrArg (fun M : S => M.toMatrix 0 0) hn
  norm_num at e

/-- Strong semismoothness at the vertex does not imply Fréchet differentiability. -/
theorem zero_not_differentiable : StronglySemismoothAt P 0 ∧ ¬DifferentiableAt ℝ P 0 := by
  refine ⟨stronglySemismoothAt_psdProjection 0, fun hd => ?_⟩
  exact zero_not_linear ⟨_, hasRightDerivative_fderiv hd⟩

/-- An invertible perturbation of a rank-one base for each nonzero parameter. -/
def edge (t : ℝ) : SymmetricMatrix (Fin 2) :=
  ofMatrix !![1, t; t, 0] (by ext i j; fin_cases i <;> fin_cases j <;> simp)

theorem edge_matrix (t : ℝ) : (edge t).toMatrix = !![1, t; t, 0] := rfl

/-- These endpoints do not commute with the base. Although the determinant
vanishes quadratically, the same remainder constant works for every nonzero step. -/
theorem uniform_crossing :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ≠ 0 →
      (edge t).toMatrix.det = -(t ^ 2) ∧
      (edge t).toMatrix * (edge 0).toMatrix ≠ (edge 0).toMatrix * (edge t).toMatrix ∧
      ‖(edge t).spectralAbs - (edge 0).spectralAbs -
        fderiv ℝ spectralAbs (edge t) (edge t - edge 0)‖ ≤ C * t ^ 2 := by
  obtain ⟨C, hC, hb⟩ := spectralAbs_quadratic_remainder (edge 0)
  refine ⟨C * 2, by positivity, fun t ht => ?_⟩
  have hd : (edge t).toMatrix.det = -(t ^ 2) := by
    norm_num [edge_matrix, Matrix.det_fin_two, sq]
  refine ⟨hd, ?_, ?_⟩
  · intro he
    have h := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => A 1 0) he
    norm_num [edge_matrix, Matrix.mul_apply, Fin.sum_univ_two, ht] at h
  · have hn : ‖edge t - edge 0‖ ^ 2 = 2 * t ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_trace]
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, edge_matrix]
      ring
    rw [mul_assoc, ← hn]
    exact hb (edge t) (by rw [hd]; exact neg_ne_zero.mpr (pow_ne_zero _ ht))

/-- At singular endpoints, replacing a generalized derivative by Lean's default
zero `fderiv` invalidates the quadratic estimate, even along a ray of PSD matrices. -/
theorem singular_endpoint_failure :
    let X := edge 0
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ Y in 𝓝 X,
      ‖Y.spectralAbs - X.spectralAbs - fderiv ℝ spectralAbs Y (Y - X)‖ ≤ C * ‖Y - X‖ ^ 2 := by
  intro X
  rintro ⟨C, hC, hb⟩
  have hlim : Tendsto (fun t : ℝ => (1 + t) • X) (𝓝[>] 0) (𝓝 X) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero, one_smul] using (ht.const_add 1).smul (tendsto_const_nhds (x := X))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 / C :=
    (eventually_lt_nhds (by positivity)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ⟨ht, hs⟩, hb⟩ := ((hp.and hs).and (hlim.eventually hb)).exists
  have hX : X.toMatrix.PosSemidef := by
    have he : X.toMatrix = diagonal ![1, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [X, edge_matrix, diagonal_apply]
    rw [he, posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have hn : ‖X‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, inner_eq_trace]
    norm_num [X, edge_matrix, trace, Matrix.mul_apply, Fin.sum_univ_two]
  have hd : ¬DifferentiableAt ℝ spectralAbs ((1 + t) • X) := by
    rw [differentiableAt_spectralAbs_iff_det_ne_zero]
    norm_num [Matrix.det_smul, X, edge_matrix, Matrix.det_fin_two]
  have ha : X.spectralAbs = X := (spectralAbs_eq_iff _ _).mpr ⟨hX, rfl⟩
  have hy : ((1 + t) • X).spectralAbs = (1 + t) • X :=
    (spectralAbs_eq_iff _ _).mpr ⟨hX.smul (by positivity), rfl⟩
  rw [fderiv_zero_of_not_differentiableAt hd, hy, ha] at hb
  change ‖(1 + t) • X - X - 0‖ ≤ _ at hb
  rw [sub_zero, add_smul, one_smul, add_sub_cancel_left, norm_smul_of_nonneg ht.le,
    hn, mul_one] at hb
  nlinarith [mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hs) ht]

/-- With no coordinates the determinant is one. The estimate at zero is
unconditional, and both projection and absolute value remain strongly semismooth. -/
theorem empty_index :
    let X : SymmetricMatrix (Fin 0) := 0
    StronglySemismoothAt spectralAbs X ∧
    StronglySemismoothAt (coneProjection (positiveSemidefiniteCone (Fin 0))) X ∧
    ∃ C : ℝ, 0 < C ∧ ∀ Y : SymmetricMatrix (Fin 0),
      ‖Y.spectralAbs - X.spectralAbs - fderiv ℝ spectralAbs Y (Y - X)‖ ≤ C * ‖Y - X‖ ^ 2 := by
  intro X
  obtain ⟨C, hC, hb⟩ := spectralAbs_quadratic_remainder X
  exact ⟨stronglySemismoothAt_spectralAbs X, stronglySemismoothAt_psdProjection X,
    C, hC, fun Y => hb Y (by rw [Matrix.det_isEmpty]; norm_num)⟩

end Optimlib.Examples.PSDSemismooth

#print axioms Optimlib.spectral_overlap_le
#print axioms Optimlib.spectralAbs_quadratic_remainder

#print axioms Optimlib.stronglySemismoothAt_spectralAbs
#print axioms Optimlib.stronglySemismoothAt_psdProjection
#print axioms Optimlib.hasRightDerivative_psdProjection
#print axioms Optimlib.inFrame_clarkeJacobian_psdProjection

#print axioms Optimlib.Examples.PSDSemismooth.roots
#print axioms Optimlib.Examples.PSDSemismooth.base
#print axioms Optimlib.Examples.PSDSemismooth.step
#print axioms Optimlib.Examples.PSDSemismooth.step_matrix
#print axioms Optimlib.Examples.PSDSemismooth.response
#print axioms Optimlib.Examples.PSDSemismooth.base_frame
#print axioms Optimlib.Examples.PSDSemismooth.directional_response
#print axioms Optimlib.Examples.PSDSemismooth.mixed_coefficient
#print axioms Optimlib.Examples.PSDSemismooth.response_entries
#print axioms Optimlib.Examples.PSDSemismooth.Kernel
#print axioms Optimlib.Examples.PSDSemismooth.kernel_positive_part
#print axioms Optimlib.Examples.PSDSemismooth.kernel_response
#print axioms Optimlib.Examples.PSDSemismooth.not_entrywise
#print axioms Optimlib.Examples.PSDSemismooth.abs_scale
#print axioms Optimlib.Examples.PSDSemismooth.zero_exact
#print axioms Optimlib.Examples.PSDSemismooth.zero_direction
#print axioms Optimlib.Examples.PSDSemismooth.zero_directions
#print axioms Optimlib.Examples.PSDSemismooth.zero_not_linear
#print axioms Optimlib.Examples.PSDSemismooth.zero_not_differentiable
#print axioms Optimlib.Examples.PSDSemismooth.edge
#print axioms Optimlib.Examples.PSDSemismooth.edge_matrix
#print axioms Optimlib.Examples.PSDSemismooth.uniform_crossing
#print axioms Optimlib.Examples.PSDSemismooth.singular_endpoint_failure
#print axioms Optimlib.Examples.PSDSemismooth.empty_index
