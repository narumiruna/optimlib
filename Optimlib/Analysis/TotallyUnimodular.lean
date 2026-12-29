/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Optimlib.Problem.IntegerProgram

/-!
# Signed constraints and integral solutions

Total unimodularity survives repeated rows, sign changes and coordinate bounds.
For a nonsingular integer matrix, the real inverse has integer columns exactly
when the determinant is `1` or `-1`.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib

open Matrix

variable {m n p R : Type*} [CommRing R] {A : Matrix m n R}

/-- Select rows with repetition and multiply each selected row by `0`, `1` or `-1`. -/
theorem tu_signedRows (hA : A.IsTotallyUnimodular) (r : p → m) (s : p → SignType) :
    (of fun i j => (s i : R) * A (r i) j).IsTotallyUnimodular := by
  rw [isTotallyUnimodular_iff] at hA ⊢
  intro k f g
  obtain ⟨t, ht⟩ := hA k (r ∘ f) g
  change (of fun i j => (s (f i) : R) * (A.submatrix (r ∘ f) g) i j).det ∈ _
  rw [det_mul_column (fun i => (s (f i) : R))]
  refine ⟨(∏ i, s (f i)) * t, ?_⟩
  rw [SignType.coe_mul, ht]
  exact congrArg (· * _) (map_prod (SignType.castHom (α := R)) (s ∘ f) Finset.univ)

/-- Write equalities as pairs of opposite inequalities. -/
theorem tu_fromRows_neg (hA : A.IsTotallyUnimodular) :
    (fromRows A (-A)).IsTotallyUnimodular := by
  convert tu_signedRows hA (Sum.elim id id) (Sum.elim (fun _ => 1) (fun _ => -1)) using 1
  ext i j
  cases i <;> simp

/-- Adjoin the rows for lower bounds on the coordinates. -/
theorem tu_fromRows_neg_one [DecidableEq n] (hA : A.IsTotallyUnimodular) :
    (fromRows A (-1 : Matrix n n R)).IsTotallyUnimodular := by
  refine hA.fromRows_unitlike fun _ i => ⟨i, -1, ?_⟩
  funext j
  by_cases hij : i = j <;> simp [Pi.single_apply, hij, eq_comm]

variable [Fintype n]

/-- Integer matrix multiplication agrees with real multiplication after casting. -/
theorem integerPoint_mulVec (M : Matrix m n ℤ) (z : n → ℤ) :
    integerPoint (M *ᵥ z) = M.map (Int.castRingHom ℝ) *ᵥ integerPoint z :=
  funext ((Int.castRingHom ℝ).map_mulVec M z)

variable [DecidableEq n] {D : Matrix n n ℤ}

/-- A nonsingular integer matrix stays nonsingular over the reals. -/
theorem det_intCast_ne_zero (hD : D.det ≠ 0) : (D.map (Int.castRingHom ℝ)).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact Int.cast_ne_zero.mpr hD

/-- With determinant `±1`, the signed Cramer vector is the unique real solution. -/
theorem integerPoint_of_unimodular (hD : D.det = 1 ∨ D.det = -1) {b : n → ℤ} {x : n → ℝ}
    (hx : D.map (Int.castRingHom ℝ) *ᵥ x = integerPoint b) : x ∈ Set.range integerPoint := by
  have hu := isUnit_iff_ne_zero.mpr (det_intCast_ne_zero (Int.isUnit_iff.mpr hD).ne_zero)
  refine ⟨D.det • D.cramer b, ?_⟩
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr hu)
  rw [hx, ← integerPoint_mulVec, mulVec_smul, mulVec_cramer, smul_smul]
  rcases hD with h | h <;> simp [h]

/-- A nonsingular integer matrix has determinant `±1` iff every column of its real
inverse is an integer point. The columns are the solutions for the coordinate vectors. -/
theorem det_eq_one_or_neg_one_iff_inverse_columns (hD : D.det ≠ 0) :
    D.det = 1 ∨ D.det = -1 ↔
      ∀ j : n, (D.map (Int.castRingHom ℝ))⁻¹ *ᵥ Pi.single j (1 : ℝ) ∈ Set.range integerPoint := by
  have hu := isUnit_iff_ne_zero.mpr (det_intCast_ne_zero hD)
  constructor
  · intro h j
    apply integerPoint_of_unimodular h (b := Pi.single j 1)
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    funext i
    simp [integerPoint, Pi.single_apply]
  · intro h
    simp only [mulVec_single_one] at h
    choose z hz using h
    let Z := of fun i j => z j i
    have hZ : Z.map (Int.castRingHom ℝ) = (D.map (Int.castRingHom ℝ))⁻¹ := by
      ext i j
      exact congrFun (hz j) i
    have hinv : D * Z = 1 := by
      apply Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective
      simp only [Matrix.map_mul, hZ, mul_nonsing_inv _ hu,
        Matrix.map_one _ (map_zero _) (map_one _)]
    apply Int.isUnit_iff.mp
    exact IsUnit.of_mul_eq_one Z.det (by rw [← det_mul, hinv, det_one])

end Optimlib
