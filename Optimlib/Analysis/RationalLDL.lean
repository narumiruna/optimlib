module

public import Optimlib.Analysis.LeadingFactor
public import Optimlib.Analysis.UnitLDL

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.LeadingFactor

open Matrix

variable {n j : ℕ}
local notation "Sq" => Matrix (Fin n) (Fin n) ℝ

variable {S : Matrix (Fin n) (Fin n) ℝ}

def lower (S : Sq) : Sq :=
  Matrix.of fun i k => columnMinor S k i / leading S k.isLt

def pivot (S : Sq) (k : Fin n) : ℝ :=
  leading S k.isLt / leading S k.isLt.le

def factor (G S : Sq) : Sq :=
  Gᵀ⁻¹ * lower (Gᵀ * S * G)

theorem leading_pos (hS : S.PosDef) (hj : j ≤ n) : 0 < leading S hj :=
  (hS.submatrix (Fin.castLE_injective hj)).det_pos

theorem pivot_pos (hS : S.PosDef) (k : Fin n) : 0 < pivot S k :=
  div_pos (leading_pos hS _) (leading_pos hS _)

private theorem decomposition (hS : S.PosDef) :
    lower S = LDL.lower hS ∧ pivot S = LDL.diagEntries hS := by
  have he := LDL.lower_conj_diag hS
  rw [conjTranspose_eq_transpose_of_trivial, LDL.diag] at he
  have hL := LDL.isLowerTriangular_lower hS
  have ho := ldl_lower_one hS
  constructor
  · ext i k
    rw [lower, Matrix.of_apply, div_eq_iff (leading_pos hS k.isLt).ne']
    simpa only [he] using columnMinor_eq (t := LDL.diagEntries hS) hL ho k i
  ext k
  rw [pivot, div_eq_iff (leading_pos hS k.isLt.le).ne', mul_comm]
  simpa only [he] using leading_succ (t := LDL.diagEntries hS) hL ho k

theorem det_lower (hS : S.PosDef) : (lower S).det = 1 := by
  rw [(decomposition hS).1, det_of_isLowerTriangular _ (LDL.isLowerTriangular_lower hS)]
  simp [ldl_lower_one]

theorem lower_eq (hS : S.PosDef) :
    lower S * diagonal (pivot S) * (lower S)ᵀ = S := by
  obtain ⟨hl, hp⟩ := decomposition hS
  rw [hl, hp, ← conjTranspose_eq_transpose_of_trivial]
  exact LDL.lower_conj_diag hS

theorem posDef_change (hS : S.PosDef) {G : Sq} (hg : IsUnit G) : (Gᵀ * S * G).PosDef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact hS.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hg)

theorem factor_eq (hS : S.PosDef) {G : Sq} (hg : IsUnit G) :
    factor G S * diagonal (pivot (Gᵀ * S * G)) * (factor G S)ᵀ = S := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hg
  have ht : IsUnit Gᵀ.det := by rwa [det_transpose]
  unfold factor
  rw [transpose_mul, transpose_nonsing_inv, transpose_transpose, Matrix.mul_assoc Gᵀ⁻¹,
    ← Matrix.mul_assoc, Matrix.mul_assoc Gᵀ⁻¹ _ (_ᵀ),
    lower_eq (posDef_change hS hg), Matrix.mul_assoc Gᵀ S, ← Matrix.mul_assoc Gᵀ⁻¹ Gᵀ,
    Matrix.nonsing_inv_mul _ ht, Matrix.one_mul, Matrix.mul_assoc S,
    Matrix.mul_nonsing_inv _ hd, Matrix.mul_one]

end Optimlib.LeadingFactor
