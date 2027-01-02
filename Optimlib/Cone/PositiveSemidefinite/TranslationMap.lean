module

public import Optimlib.Analysis.TranslationGrid
public import Optimlib.Cone.PositiveSemidefinite.Coefficients
public import Optimlib.Cone.PositiveSemidefinite.Grid
import Optimlib.Cone.PositiveSemidefinite.DiagonalPrediction

@[expose] public section

set_option autoImplicit false

namespace Optimlib.TranslationCount

variable {n m W : ℕ}

/-- Tang and Lim, arXiv:2612.27844, §4.1, (18). -/
noncomputable def shiftMap : Shift n m →+
    (EuclideanSpace ℝ (Sym2 (Fin n)) →L[ℝ] EuclideanSpace ℝ (Fin m)) where
  toFun z := rowMap fun i => WithLp.toLp 2 fun j => (z (i, j) : ℝ)
  map_zero' := by
    ext y i
    simp [PiLp.inner_apply]
  map_add' z z' := by
    ext y i
    simp [PiLp.inner_apply, mul_add, Finset.sum_add_distrib]

theorem shiftMap_apply (z : Shift n m) (y : EuclideanSpace ℝ (Sym2 (Fin n))) (i : Fin m) :
    shiftMap z y i = ∑ j, (z (i, j) : ℝ) * y j := by
  simp [shiftMap, PiLp.inner_apply, mul_comm]

theorem entry_le_norm (z : Shift n m) (i : Fin m × Sym2 (Fin n)) :
    |(z i : ℝ)| ≤ ‖shiftMap z‖ := by
  simpa [shiftMap, EuclideanSpace.inner_single_right] using
    (PiLp.norm_apply_le (shiftMap z (EuclideanSpace.single i.2 1)) i.1).trans
      ((shiftMap z).le_opNorm _)

/-- Tang and Lim, arXiv:2612.27844, §4.2, (36). -/
theorem shiftMap_of_collision (base : Fin m → SymmetricMatrix (Fin n))
    {x y : SymmetricGrid n m W} {z z' : Shift n m}
    (he : gridPoint x + z = gridPoint y + z') (Y : SymmetricMatrix (Fin n)) :
    shiftMap (z - z') (SymmetricMatrix.coef Y) =
      (rowMap (SymmetricGrid.perturb base y) - rowMap (SymmetricGrid.perturb base x)) Y := by
  have h : z - z' = gridPoint y - gridPoint x := by
    rwa [sub_eq_sub_iff_add_eq_add, add_comm z]
  ext i
  rw [h, shiftMap_apply, sub_apply, PiLp.sub_apply, rowMap_apply, rowMap_apply,
    ← inner_sub_left, ← SymmetricMatrix.inner_upper_coef, PiLp.inner_apply]
  simp [gridPoint, SymmetricGrid.upper_perturb, mul_comm]

end Optimlib.TranslationCount
