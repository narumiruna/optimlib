module

public import Optimlib.Analysis.RationalSubspace
import Mathlib.Algebra.Order.Star.Real

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix Module

variable {ι κ : Type*}

private theorem det_le_det_add_sum_vecMulVec [Fintype κ] [DecidableEq κ] {S : Matrix κ κ ℝ}
    (hS : S.PosDef) (t : Finset ι) (v : ι → κ → ℝ) :
    S.det ≤ (S + ∑ i ∈ t, vecMulVec (v i) (v i)).det := by
  classical
  induction t using Finset.induction_on generalizing S with
  | empty => simp
  | @insert i t hi ih =>
    have hv : (vecMulVec (v i) (v i)).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (v i)
    rw [Finset.sum_insert hi, ← add_assoc]
    refine le_trans ?_ (ih (hS.add_posSemidef hv))
    rw [det_add_vecMulVec hS]
    refine le_mul_of_one_le_right hS.det_pos.le (le_add_of_nonneg_right ?_)
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (v i)

/-- Tang and Lim, arXiv:2612.27844, Lemma 9, (124). -/
theorem abs_minor_le_height [Fintype ι] [Fintype κ] [DecidableEq κ]
    {E : Submodule ℝ (ι → ℝ)} (b : Basis κ ℤ (integerLattice E)) (p : κ → ι) :
    |((Matrix.of fun i j => (b i).val (p j)).det : ℝ)| ≤ height E := by
  classical
  let Q := (basisMatrix b).map (Int.castRingHom ℝ)
  let R := Q.submatrix p id
  rw [← Int.coe_castRingHom, RingHom.map_det, ← det_transpose, height_eq b, cast_gramDet]
  change |R.det| ≤ Real.sqrt (Qᵀ * Q).det
  by_cases h : R.det = 0
  · rw [h, abs_zero]
    exact Real.sqrt_nonneg _
  have hp : Function.Injective p := fun i j hij =>
    (linearIndependent_rows_of_det_ne_zero h).injective (congrArg (fun k => Q k) hij)
  have hR : (Rᵀ * R).PosDef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      PosDef.conjTranspose_mul_self R
        (mulVec_injective_iff.mpr (linearIndependent_cols_of_det_ne_zero h))
  have hg : Rᵀ * R + ∑ i ∈ (Finset.univ.image p)ᶜ, vecMulVec (Q i) (Q i) = Qᵀ * Q := by
    ext i j
    rw [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_add_sum_compl (Finset.univ.image p), Finset.sum_image hp.injOn]
    rfl
  rw [← Real.sqrt_sq_eq_abs, ← hg]
  apply Real.sqrt_le_sqrt
  simpa only [det_mul, det_transpose, sq] using
    det_le_det_add_sum_vecMulVec hR (Finset.univ.image p)ᶜ Q

end Optimlib.RationalSubspace
