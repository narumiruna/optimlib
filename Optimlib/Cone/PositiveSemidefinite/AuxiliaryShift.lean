module

public import Optimlib.Cone.PositiveSemidefinite.ComplementDirections
public import Optimlib.Cone.PositiveSemidefinite.TranslationMap
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

namespace Optimlib.SymmetricMatrix

theorem norm_upper_le_norm {ι : Type*} [Fintype ι] (Y : SymmetricMatrix ι) :
    ‖upper Y‖ ≤ ‖Y‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← inner_upper_coef Y Y]
  simp only [PiLp.inner_apply, Real.inner_apply]
  refine sum_le_sum fun q _ => ?_
  rw [coef_apply]
  split <;> nlinarith [sq_nonneg (upper Y q)]

end Optimlib.SymmetricMatrix

namespace Optimlib.AuxiliaryGrid

open SymmetricMatrix TranslationCount

variable {m n r H : ℕ} {W : ℝ}

local notation "J" => Sym2 (Fin n)
local notation "S" => SymmetricMatrix (Fin n)

noncomputable def rows (a : Fin m → S) (v : Shift n m) (i : Fin m) : S :=
  a i + upper.symm (column fun j => v (i, j))

theorem rows_gridPoint (a : Fin m → S) (u : SymmetricGrid n m H) :
    rows a (gridPoint u) = SymmetricGrid.perturb a u := by
  funext i
  ext j k
  simp [rows, gridPoint, column, integerPoint, SymmetricGrid.perturb_apply]

def vectorShift (b : Fin r → Fin m → ℤ) (p : SymmetricGrid n r H) : Shift n m :=
  fun t => ∑ k, b k t.1 * (p k t.2).val

def matrixShift (b : Fin r → J → ℤ) (p : Fin m → Fin r → Fin H) : Shift n m :=
  fun t => ∑ k, b k t.2 * (p t.1 k).val

noncomputable def matrix (z : J → ℤ) : S := upper.symm (column z)

theorem matrix_entry (z : J → ℤ) (i j : Fin n) :
    (matrix z).toMatrix i j = (z s(i, j) : ℝ) := rfl

theorem IsComplement.matrix_lower {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (h : IsComplement W E b) (u : EuclideanSpace ℝ (Fin r)) :
    ‖u‖ ≤ ‖∑ i, u i • matrix (b i)‖ := by
  refine le_trans ?_ (norm_upper_le_norm _)
  simp only [map_sum, map_smul, matrix, LinearEquiv.apply_symm_apply]
  exact h.lower u

theorem IsComplement.matrix_inner {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (h : IsComplement W E b) {Y : S} (hy : (coef Y).ofLp ∈ E) (k : Fin r) :
    ⟪matrix (b k), Y⟫ = 0 := by
  rw [← inner_upper_coef, matrix, LinearEquiv.apply_symm_apply]
  exact h.orthogonal k hy

/-- Tang and Lim, arXiv:2612.27844, Lemma 10, (91b). -/
theorem IsComplement.matrix_span {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (h : IsComplement W E b) :
    Submodule.span ℝ (Set.range (matrix ∘ b)) =
      (E.comap (coef.trans (EuclideanSpace.equiv J ℝ).toLinearEquiv).toLinearMap)ᗮ := by
  rw [show matrix ∘ b = upper.symm.toLinearMap ∘ (column ∘ b) from rfl, Set.range_comp,
    ← Submodule.map_span, h.span]
  ext Y
  rw [Submodule.mem_map, Submodule.mem_orthogonal']
  constructor
  · rintro ⟨y, hy, rfl⟩ X hx
    rw [← inner_upper_coef, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    exact (Submodule.mem_orthogonal' _ _).mp hy (coef X) ⟨(coef X).ofLp, hx, rfl⟩
  · intro hY
    refine ⟨upper Y, (Submodule.mem_orthogonal' _ _).mpr ?_, upper.symm_apply_apply Y⟩
    rintro _ ⟨z, hz, rfl⟩
    let x := (EuclideanSpace.equiv J ℝ).symm z
    have hx : (coef (coef.symm x)).ofLp ∈ E := by rw [LinearEquiv.apply_symm_apply]; exact hz
    have hh := hY (coef.symm x) hx
    rw [← inner_upper_coef, LinearEquiv.apply_symm_apply] at hh
    exact hh

theorem rows_vectorShift (a : Fin m → S) (v : Shift n m) (b : Fin r → Fin m → ℤ)
    (p : SymmetricGrid n r H) (i : Fin m) :
    rows a (v + vectorShift b p) i =
      rows a v i + ∑ k, (b k i : ℝ) • matrix (fun j => (p k j).val) := by
  apply upper.injective
  ext j
  simp [rows, matrix, column, integerPoint, vectorShift, add_assoc]

theorem rows_matrixShift (a : Fin m → S) (v : Shift n m) (b : Fin r → J → ℤ)
    (p : Fin m → Fin r → Fin H) (i : Fin m) :
    rows a (v + matrixShift b p) i =
      rows a v i + ∑ k, ((p i k).val : ℝ) • matrix (b k) := by
  apply upper.injective
  ext j
  simp [rows, matrix, column, integerPoint, matrixShift, add_assoc, mul_comm]

/-- Tang and Lim, arXiv:2612.27844, Lemma 11, (93). -/
theorem IsComplement.adjoint_eq {E : Submodule ℝ (Fin m → ℝ)} {b : Fin r → Fin m → ℤ}
    (h : IsComplement W E b) {x : EuclideanSpace ℝ (Fin m)} (hx : x.ofLp ∈ E)
    (a : Fin m → S) (v : Shift n m) (p : SymmetricGrid n r H) :
    (rowMap (rows a (v + vectorShift b p))).adjoint x = (rowMap (rows a v)).adjoint x := by
  have ho (k : Fin r) : ∑ i, x i * (b k i : ℝ) = 0 := by
    simpa [PiLp.inner_apply, column, integerPoint] using h.orthogonal k hx
  simp only [adjoint_rowMap_apply, rows_vectorShift, smul_add, Finset.smul_sum, smul_smul,
    sum_add_distrib]
  rw [sum_comm (f := fun i k => (x i * (b k i : ℝ)) • matrix (fun j => (p k j).val))]
  simp only [← sum_smul, ho, zero_smul, sum_const_zero, add_zero]

/-- Tang and Lim, arXiv:2612.27844, Lemma 11, (93). -/
theorem IsComplement.apply_eq {E : Submodule ℝ (J → ℝ)} {b : Fin r → J → ℤ}
    (h : IsComplement W E b) {Y : S} (hy : (coef Y).ofLp ∈ E)
    (a : Fin m → S) (v : Shift n m) (p : Fin m → Fin r → Fin H) :
    rowMap (rows a (v + matrixShift b p)) Y = rowMap (rows a v) Y := by
  ext i
  simp only [rowMap_apply, rows_matrixShift, inner_add_left, sum_inner, real_inner_smul_left,
    h.matrix_inner hy, mul_zero, sum_const_zero, add_zero]

end Optimlib.AuxiliaryGrid
