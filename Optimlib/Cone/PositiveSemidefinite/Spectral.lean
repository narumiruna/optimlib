/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Optimlib.Cone.PositiveSemidefinite.Basic
public import Optimlib.Cone.Projection

@[expose] public section

noncomputable section

open scoped MatrixOrder
open Matrix

namespace Optimlib

variable {ι : Type*} [Fintype ι]

section Spectral

variable [DecidableEq ι]

namespace SymmetricMatrix

/-- The positive part replaces each negative eigenvalue by zero. -/
def posPart (x : SymmetricMatrix ι) : SymmetricMatrix ι :=
  ofMatrix x.toMatrix⁺ (CFC.posPart_nonneg x.toMatrix).posSemidef.isHermitian

@[simp] theorem toMatrix_posPart (x : SymmetricMatrix ι) : x.posPart.toMatrix = x.toMatrix⁺ := rfl

theorem posPart_mem (x : SymmetricMatrix ι) : x.posPart ∈ positiveSemidefiniteCone ι :=
  (CFC.posPart_nonneg x.toMatrix).posSemidef

end SymmetricMatrix

/-- The spectral positive and negative parts are complementary in the trace inner product. -/
theorem coneProjection_positiveSemidefiniteCone_eq_posPart (x : SymmetricMatrix ι) :
    coneProjection (positiveSemidefiniteCone ι) x = x.posPart := by
  have hn := (CFC.negPart_nonneg x.toMatrix).posSemidef
  let n := SymmetricMatrix.ofMatrix x.toMatrix⁻ hn.isHermitian
  have h : x.posPart - n = x :=
    SymmetricMatrix.ext (CFC.posPart_sub_negPart x.toMatrix x.isHermitian)
  have hp := coneProjection_sub_eq_iff (positiveSemidefiniteCone ι) x.posPart n
  rw [h, innerDual_positiveSemidefiniteCone, SymmetricMatrix.inner_eq_trace] at hp
  refine hp.mpr ⟨x.posPart_mem, hn, ?_⟩
  rw [SymmetricMatrix.toMatrix_posPart, show n.toMatrix = x.toMatrix⁻ from rfl,
    CFC.posPart_mul_negPart, Matrix.trace_zero]

/-- The Frobenius projection truncates the eigenvalues in an orthonormal eigenbasis. -/
theorem toMatrix_coneProjection_positiveSemidefiniteCone (x : SymmetricMatrix ι) :
    (coneProjection (positiveSemidefiniteCone ι) x).toMatrix =
      Unitary.conjStarAlgAut ℝ _ x.isHermitian.eigenvectorUnitary
        (diagonal fun i => max (x.isHermitian.eigenvalues i) 0) := by
  rw [coneProjection_positiveSemidefiniteCone_eq_posPart, SymmetricMatrix.toMatrix_posPart,
    CFC.posPart_def, cfcₙ_eq_cfc, x.isHermitian.cfc_eq]
  rfl

namespace SymmetricMatrix

/-- The spectral square root applies `Real.sqrt` to each eigenvalue, including at zero. -/
def sqrt (x : SymmetricMatrix ι) : SymmetricMatrix ι :=
  ofMatrix (cfc Real.sqrt x.toMatrix) (cfc_predicate Real.sqrt x.toMatrix)

theorem toMatrix_sqrt (x : SymmetricMatrix ι) :
    x.sqrt.toMatrix = Unitary.conjStarAlgAut ℝ _ x.isHermitian.eigenvectorUnitary
      (diagonal fun i => Real.sqrt (x.isHermitian.eigenvalues i)) :=
  x.isHermitian.cfc_eq Real.sqrt

theorem sqrt_mem (x : SymmetricMatrix ι) : x.sqrt ∈ positiveSemidefiniteCone ι :=
  (cfc_nonneg (a := x.toMatrix) (fun t _ => Real.sqrt_nonneg t)).posSemidef

/-- On the cone the spectral formula agrees with the nonnegative matrix square root. -/
theorem toMatrix_sqrt_of_mem {x : SymmetricMatrix ι} (hx : x ∈ positiveSemidefiniteCone ι) :
    x.sqrt.toMatrix = CFC.sqrt x.toMatrix := by
  rw [CFC.sqrt_eq_real_sqrt _ ((mem_positiveSemidefiniteCone x).mp hx).nonneg, cfcₙ_eq_cfc]
  rfl

/-- A positive semidefinite square root is necessarily the spectral square root. -/
theorem sqrt_eq_iff {x : SymmetricMatrix ι} (hx : x ∈ positiveSemidefiniteCone ι)
    (y : SymmetricMatrix ι) :
    x.sqrt = y ↔ y ∈ positiveSemidefiniteCone ι ∧ y.toMatrix * y.toMatrix = x.toMatrix := by
  have h := ((mem_positiveSemidefiniteCone x).mp hx).nonneg
  constructor
  · rintro rfl
    refine ⟨x.sqrt_mem, ?_⟩
    rw [toMatrix_sqrt_of_mem hx, CFC.sqrt_mul_sqrt_self _ h]
  · rintro ⟨hy, hsq⟩
    apply ext
    rw [toMatrix_sqrt_of_mem hx]
    exact (CFC.sqrt_eq_iff _ _ h ((mem_positiveSemidefiniteCone y).mp hy).nonneg).mpr hsq

end SymmetricMatrix

end Spectral

/-- Every positive semidefinite matrix has a unique positive semidefinite square root. -/
theorem SymmetricMatrix.existsUnique_sqrt {x : SymmetricMatrix ι}
    (hx : x ∈ positiveSemidefiniteCone ι) :
    ∃! y : SymmetricMatrix ι, y ∈ positiveSemidefiniteCone ι ∧
      y.toMatrix * y.toMatrix = x.toMatrix := by
  classical
  exact ⟨x.sqrt, (sqrt_eq_iff hx _).mp rfl, fun y hy => ((sqrt_eq_iff hx y).mpr hy).symm⟩

end Optimlib
