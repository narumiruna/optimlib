module

public import Optimlib.Analysis.SparseCover
public import Optimlib.Cone.PositiveSemidefinite.VectorSubspace

@[expose] public section

set_option autoImplicit false

open Finset Module
open scoped Matrix.Norms.L2Operator BigOperators RealInnerProductSpace

namespace Optimlib.SymmetricGrid

variable {n m s W : ℕ} [NeZero n] {B η : ℝ}

local notation "S" => SymmetricMatrix (Fin n)
local notation "V" => EuclideanSpace ℝ (Fin m)
local notation "U" => SymmetricGrid n m W

open scoped Classical in
def PrimalSparseEvent (base : Fin m → S) (b : V) (B : ℝ) (s : ℕ) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpPrimalMargin A b| ≤ (B ^ 56)⁻¹ ∧
    ∃ x : V, (univ.filter fun i => x i ≠ 0).card ≤ s ∧ ‖x.ofLp‖ = 1 ∧
      -(B ^ 56)⁻¹ ≤ min (A.adjoint x).minEigenvalue (-⟪b, x⟫)

open scoped Classical in
def DualSparseEvent (base : Fin m → S) (c : S) (B : ℝ) (s : ℕ) (u : U) : Prop :=
  let A := rowMap (perturb base u)
  |sdpDualMargin A c| ≤ (B ^ 56)⁻¹ ∧
    ∃ x : V, (univ.filter fun i => x i ≠ 0).card ≤ s ∧
      ∃ t : ℝ, 0 ≤ t ∧ ‖(t, x.ofLp)‖ = 1 ∧
        -(B ^ 56)⁻¹ ≤ (t • c + A.adjoint x).minEigenvalue

variable [NeZero W]

theorem primal_sparse_le (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (base : Fin m → S) (b : V)
    (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hb : B⁻¹ ≤ ‖b.ofLp‖) (hη : 0 < η) (hgap : (s : ℝ) ≤ (1 - η) * m)
    (hw : (n : ℝ) ^ (578 / η) ≤ W)
    [DecidablePred (PrimalSparseEvent base b B s (W := W))] :
    (𝔼 u : U, if PrimalSparseEvent base b B s u then (1 : ℝ) else 0) ≤
      (W : ℝ) ^ (-(η * m / 2)) := by
  classical
  refine le_trans ?_ (sparse_probability_le 288 hn hη hgap (by norm_num; exact hw))
  refine expect_le_of_sparse_cover _ (fun E u =>
    -(B ^ 56)⁻¹ ≤ sdpPrimalMarginOn (rowMap (perturb base u)) b E ∧
      sdpPrimalMargin (rowMap (perturb base u)) b ≤ (B ^ 56)⁻¹) hsm.le ?_
    (fun E he => primal_subspace_le hn hs hsm hmn base b E he hB hnB hmB ha hb)
  rintro u ⟨hu, x, hx, hnorm, hv⟩
  refine ⟨x, hx, fun E he hxE => ⟨hv.trans ?_, (abs_le.mp hu).2⟩⟩
  have hE : E ≠ ⊥ := Submodule.one_le_finrank_iff.mp (hs.trans_eq he.symm)
  exact (isGreatest_sdpPrimalMarginOn _ b hE).2 ⟨x, ⟨hxE, hnorm⟩, rfl⟩

theorem dual_sparse_le (hn : 2 ≤ n) (hs : 1 ≤ s) (hsm : s < m)
    (hmn : m < n * (n + 1) / 2) (base : Fin m → S) (c : S)
    (hB : 16 ≤ B) (hnB : (2 : ℝ) ^ n ≤ B) (hmB : (m : ℝ) ≤ B)
    (ha : ∀ u : U, ∑ i, ‖(perturb base u i).toMatrix‖ ≤ B)
    (hc : c.minEigenvalue ≤ -B⁻¹) (hη : 0 < η) (hgap : (s : ℝ) ≤ (1 - η) * m)
    (hw : (n : ℝ) ^ (578 / η) ≤ W)
    [DecidablePred (DualSparseEvent base c B s (W := W))] :
    (𝔼 u : U, if DualSparseEvent base c B s u then (1 : ℝ) else 0) ≤
      (W : ℝ) ^ (-(η * m / 2)) := by
  classical
  refine le_trans ?_ (sparse_probability_le 288 hn hη hgap (by norm_num; exact hw))
  refine expect_le_of_sparse_cover _ (fun E u =>
    -(B ^ 56)⁻¹ ≤ sdpDualMarginOn (rowMap (perturb base u)) c E ∧
      sdpDualMargin (rowMap (perturb base u)) c ≤ (B ^ 56)⁻¹) hsm.le ?_
    (fun E he => dual_subspace_le hn hs hsm hmn base c E he hB hnB hmB ha hc)
  rintro u ⟨hu, x, hx, t, ht, hnorm, hv⟩
  refine ⟨x, hx, fun E he hxE => ⟨hv.trans ?_, (abs_le.mp hu).2⟩⟩
  exact (isGreatest_sdpDualMarginOn _ c E).2 ⟨(t, x), ⟨hxE, ht, hnorm⟩, rfl⟩

end Optimlib.SymmetricGrid
