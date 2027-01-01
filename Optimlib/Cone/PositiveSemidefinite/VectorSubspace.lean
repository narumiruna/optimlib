module

public import Optimlib.Analysis.PivotCover
public import Optimlib.Analysis.PivotRounding
public import Optimlib.Cone.PositiveSemidefinite.Grid
public import Optimlib.Cone.PositiveSemidefinite.RestrictedMargin

@[expose] public section

set_option autoImplicit false

namespace Optimlib.SymmetricGrid

open Finset Module SymmetricMatrix
open scoped Matrix.Norms.L2Operator BigOperators Classical

variable {n m s W : ℕ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)

private theorem toMatrix_adjoint_rowMap (a : Fin m → S) (x : V) :
    ((rowMap a).adjoint x).toMatrix = ∑ i, x i • (a i).toMatrix := by
  rw [adjoint_rowMap_apply]
  exact Submodule.coe_sum (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ))
    (fun i => x i • a i) univ

variable [NeZero n] [NeZero W] {B : ℝ}

theorem primal_subspace_le (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (base : Fin m → S) (b : V) (E : Submodule ℝ V)
    (he : finrank ℝ E = s) (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) :
    (𝔼 u : SymmetricGrid n m W, if -(B ^ 56)⁻¹ ≤ sdpPrimalMarginOn (rowMap (perturb base u)) b E ∧
      sdpPrimalMargin (rowMap (perturb base u)) b ≤ (B ^ 56)⁻¹ then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv
  refine PivotRecords.expect_le_of_fits hn hs hsm hmn (fun i => (base i).toMatrix) 0 b.ofLp
    (B ^ 48)⁻¹ (E.map e.toLinearMap) ((e.finrank_map_eq E).trans he) _ ?_
  rintro ω ⟨hl, hu⟩
  have hE : E ≠ ⊥ := Submodule.one_le_finrank_iff.mp (hs.trans_eq he.symm)
  obtain ⟨x, hxE, Y, u, hx, _, hY, htr, hr, hz, ht⟩ :=
    exists_sdpPrimalMarginOn_normalized_witness (A := rowMap (perturb base ω)) hE hB
      (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le (ha ω) hy) hb hl hu
  simp only [rowMap_apply, inner_eq_trace, toMatrix_add, toMatrix_smul, toMatrix_one,
    Matrix.one_mul, toMatrix_adjoint_rowMap] at htr hr hz ht
  refine PivotRecords.exists_fit (A := fun i => (perturb base ω i).toMatrix)
    (E := E.map e.toLinearMap) (x := x.ofLp) (v := 0) (u := u) hB hnB hmB
    (ha ω) (.inl rfl) ⟨x, hxE, rfl⟩ hx hY htr hr ?_ ?_
  · simpa only [PivotRecords.pencil, zero_smul, zero_add] using hz
  · simpa only [PivotRecords.pencil, zero_smul, zero_add] using ht

theorem dual_subspace_le (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (base : Fin m → S) (c : S) (E : Submodule ℝ V)
    (he : finrank ℝ E = s) (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : SymmetricGrid n m W, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hc : c.minEigenvalue ≤ -B⁻¹) :
    (𝔼 u : SymmetricGrid n m W, if -(B ^ 56)⁻¹ ≤ sdpDualMarginOn (rowMap (perturb base u)) c E ∧
      sdpDualMargin (rowMap (perturb base u)) c ≤ (B ^ 56)⁻¹ then (1 : ℝ) else 0) ≤
      (n : ℝ) ^ (288 * m) / (W : ℝ) ^ (m - s) := by
  let e := (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv
  refine PivotRecords.expect_le_of_fits hn hs hsm hmn (fun i => (base i).toMatrix) c.toMatrix 0
    (B ^ 48)⁻¹ (E.map e.toLinearMap) ((e.finrank_map_eq E).trans he) _ ?_
  rintro ω ⟨hl, hu⟩
  obtain ⟨x, hxE, Y, t, hx, _, hY, htr, hr, hz, ht⟩ :=
    exists_sdpDualMarginOn_normalized_witness (A := rowMap (perturb base ω)) hB
      (fun _ hy => sum_abs_le_mul_trace_of_opNorm_sum_le (ha ω) hy) hc hl hu
  simp only [rowMap_apply, inner_eq_trace, toMatrix_add, toMatrix_smul, toMatrix_one,
    Matrix.one_mul, toMatrix_adjoint_rowMap] at htr hr hz ht
  refine PivotRecords.exists_fit (A := fun i => (perturb base ω i).toMatrix)
    (E := E.map e.toLinearMap) (x := x.ofLp) (v := t) (u := 0) hB hnB hmB
    (ha ω) (.inr rfl) ⟨x, hxE, rfl⟩ hx hY htr ?_ hz ht
  simpa only [zero_mul, sub_zero] using hr

end Optimlib.SymmetricGrid
