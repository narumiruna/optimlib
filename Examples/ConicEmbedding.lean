import Optimlib

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Examples.ConicEmbedding

section SecondOrder

local notation "K" => secondOrderCone ℝ
local notation "A" => WithLp.sndL 2 ℝ ℝ ℝ
local notation "c" => socUnit ℝ
local notation "x" => WithLp.toLp 2 ((1 : ℝ), (1 : ℝ))

theorem norm_embedding : IsHomogeneousSolution K A 1 c x 1 1 := by
  obtain ⟨hx, hy⟩ := socNorm_optimal (1 : ℝ)
  refine isHomogeneousSolution_one_iff.mpr ⟨?_, ?_, ?_⟩
  · simpa using hx.1
  · simpa [NormedSpace.normalize, socUnit] using hy.1
  · norm_num [socUnit, WithLp.prod_inner_apply]

theorem norm_shadow :
    socPosPart (x - (c - (A).adjoint 1)) = x ∧
      x ∈ minimizers (fun z => ⟪c, z⟫) (conicFeasible K A 1) := by
  obtain ⟨hx, hy, _⟩ := isHomogeneousSolution_one_iff.mp norm_embedding
  have hc : (x, c - (A).adjoint 1) ∈ socComplementaritySet ℝ :=
    ⟨hx.2, mem_conicDualFeasible_soc.mp hy, by simpa using norm_embedding.complementary.1⟩
  rw [← coneProjection_secondOrderCone_eq_socPosPart]
  exact ⟨(mem_socComplementaritySet_iff _ _).mp hc, (socp_optimal_of_complementary hx.1 hc).1⟩

end SecondOrder

section Semidefinite

open SymmetricMatrix

local notation "K" => positiveSemidefiniteCone (Fin 2)
local notation "A" => traceCLM (Fin 2)
local notation "x" => ofMatrix _ (Matrix.isHermitian_diagonal ![(0 : ℝ), 1])
local notation "s" => ofMatrix _ (Matrix.isHermitian_diagonal ![(2 : ℝ), 0])
local notation "c" => (s + 1)

theorem trace_embedding : IsHomogeneousSolution K A 1 c x 1 1 := by
  have hx : x ∈ conicFeasible K A 1 := by
    rw [mem_sdpFeasible_iff]
    norm_num [Matrix.trace_diagonal, Fin.sum_univ_two, Matrix.posSemidef_diagonal_iff,
      Fin.forall_fin_two]
  have hy : (1 : ℝ) ∈ conicDualFeasible K A c := by
    rw [mem_sdpDualFeasible_iff]
    norm_num [Matrix.posSemidef_diagonal_iff, Fin.forall_fin_two]
  refine isHomogeneousSolution_one_iff.mpr ⟨hx, hy, (sdp_eq_iff_mul_eq_zero hx hy).mpr ?_⟩
  simp only [adjoint_traceCLM_apply, one_smul, add_sub_cancel_right, toMatrix_ofMatrix,
    Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]

theorem trace_shadow :
    (x - s).posPart = x ∧
      x ∈ minimizers (fun z => ((c).toMatrix * z.toMatrix).trace) (conicFeasible K A 1) := by
  obtain ⟨hx, hy, he⟩ := isHomogeneousSolution_one_iff.mp trace_embedding
  have h := (coneProjection_sub_eq_iff K x (c - (A).adjoint 1)).mpr
    ⟨hx.2, hy, by simpa using trace_embedding.complementary.1⟩
  simp only [coneProjection_positiveSemidefiniteCone_eq_posPart, adjoint_traceCLM_apply,
    one_smul, add_sub_cancel_right] at h
  exact ⟨h, (sdp_optimal_of_mul_eq_zero hx hy ((sdp_eq_iff_mul_eq_zero hx hy).mp he)).1⟩

theorem trace_fixed_point :
    let u : HomogeneousSpace (SymmetricMatrix (Fin 2)) ℝ := WithLp.toLp 2 (x, WithLp.toLp 2 (1, 1))
    let w := u - homogeneousOperator A 1 c u
    homogeneousDR K A 1 c w = w ∧ coneProjection (homogeneousCone K ℝ) w = u := by
  intro u
  exact homogeneousDR_of_solution K A 1 c u trace_embedding

end Semidefinite

end Optimlib.Examples.ConicEmbedding

#print axioms Optimlib.Examples.ConicEmbedding.norm_embedding
#print axioms Optimlib.Examples.ConicEmbedding.norm_shadow
#print axioms Optimlib.Examples.ConicEmbedding.trace_embedding
#print axioms Optimlib.Examples.ConicEmbedding.trace_shadow
#print axioms Optimlib.Examples.ConicEmbedding.trace_fixed_point
