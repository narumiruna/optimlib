module

public import Optimlib.Cone.PositiveSemidefinite.Basic
public import Mathlib.Analysis.Convex.Continuous

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.SymmetricMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def minEigenvalue (X : SymmetricMatrix ι) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty X.isHermitian.eigenvalues

theorem minEigenvalue_nonneg_iff (X : SymmetricMatrix ι) :
    0 ≤ X.minEigenvalue ↔ X.toMatrix.PosSemidef := by
  rw [X.isHermitian.posSemidef_iff_eigenvalues_nonneg]
  simp [minEigenvalue, Finset.le_inf'_iff, Pi.le_def]

theorem minEigenvalue_pos_iff (X : SymmetricMatrix ι) :
    0 < X.minEigenvalue ↔ X.toMatrix.PosDef := by
  rw [X.isHermitian.posDef_iff_eigenvalues_pos]
  simp [minEigenvalue, Finset.lt_inf'_iff]

theorem le_minEigenvalue_iff (X : SymmetricMatrix ι) (r : ℝ) :
    r ≤ X.minEigenvalue ↔ (X - r • 1).toMatrix.PosSemidef := by
  have he : (X - r • 1).toMatrix =
      Unitary.conjStarAlgAut ℝ _ X.isHermitian.eigenvectorUnitary
        (Matrix.diagonal X.isHermitian.eigenvalues - r • 1) := by
    rw [toMatrix_sub, toMatrix_smul, toMatrix_one, map_sub, map_smul, map_one]
    exact congrArg (· - r • 1) X.isHermitian.spectral_theorem
  rw [he, ← Matrix.diagonal_one', ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  simp [minEigenvalue, Finset.le_inf'_iff, Matrix.posSemidef_diagonal_iff, sub_nonneg,
    Matrix.IsUnit.posSemidef_star_right_conjugate_iff Unitary.isUnit_coe]

theorem minEigenvalue_add_smul_one (X : SymmetricMatrix ι) (r : ℝ) :
    (X + r • 1).minEigenvalue = X.minEigenvalue + r := by
  apply eq_of_forall_le_iff
  intro t
  rw [← sub_le_iff_le_add, le_minEigenvalue_iff, le_minEigenvalue_iff, sub_smul]
  rw [sub_sub_eq_add_sub]

theorem add_le_minEigenvalue_add (X Y : SymmetricMatrix ι) :
    X.minEigenvalue + Y.minEigenvalue ≤ (X + Y).minEigenvalue := by
  rw [le_minEigenvalue_iff, add_smul, add_sub_add_comm, toMatrix_add]
  exact ((X.le_minEigenvalue_iff _).mp le_rfl).add ((Y.le_minEigenvalue_iff _).mp le_rfl)

theorem mul_le_minEigenvalue_smul (X : SymmetricMatrix ι) {r : ℝ} (hr : 0 ≤ r) :
    r * X.minEigenvalue ≤ (r • X).minEigenvalue := by
  rw [le_minEigenvalue_iff, mul_smul, ← smul_sub, toMatrix_smul]
  exact ((X.le_minEigenvalue_iff _).mp le_rfl).smul hr

theorem concaveOn_minEigenvalue :
    ConcaveOn ℝ Set.univ (minEigenvalue (ι := ι)) := by
  refine ⟨convex_univ, fun X _ Y _ a b ha hb hab => ?_⟩
  rw [le_minEigenvalue_iff, smul_eq_mul, smul_eq_mul, add_smul, mul_smul, mul_smul,
    add_sub_add_comm, ← smul_sub, ← smul_sub]
  exact convex_positiveSemidefiniteCone ι
    ((X.le_minEigenvalue_iff _).mp le_rfl) ((Y.le_minEigenvalue_iff _).mp le_rfl) ha hb hab

@[fun_prop] theorem continuous_minEigenvalue : Continuous (minEigenvalue (ι := ι)) :=
  continuousOn_univ.mp (concaveOn_minEigenvalue.continuousOn isOpen_univ)

end Optimlib.SymmetricMatrix
