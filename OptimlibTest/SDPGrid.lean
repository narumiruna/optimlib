import Optimlib

set_option autoImplicit false

open Finset Optimlib.SymmetricGrid
open scoped BigOperators RealInnerProductSpace

noncomputable section

namespace Optimlib.Examples.SDPGrid

variable {W : ℕ}

local notation "S" => SymmetricMatrix (Fin 1)
local notation "E" => EuclideanSpace ℝ (Fin 1)

def scalar (u : SymmetricGrid 1 1 W) : S →L[ℝ] E := rowMap (perturb 0 u)

private theorem scalar_adjoint (u : SymmetricGrid 1 1 W) (x : E) :
    (scalar u).adjoint x = (x 0 * (u 0 s(0, 0)).val) • (1 : S) := by
  rw [scalar, adjoint_rowMap_apply, Fin.sum_univ_one]
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [perturb_apply]

theorem scalar_zero_iff [NeZero W] (u : SymmetricGrid 1 1 W) :
    (sdpPrimalMargin (scalar u) (!₂[-1]) = 0 ↔ u = 0) ∧
    (sdpDualMargin (scalar u) (-1) = 0 ↔ u = 0) := by
  by_cases hu : u = 0
  · subst u
    have hz (x : E) : (scalar (0 : SymmetricGrid 1 1 W)).adjoint x = 0 := by
      simp [scalar_adjoint]
    simp only [iff_true]
    constructor
    · apply le_antisymm
      · rw [← not_lt, sdpPrimalMargin_pos_iff]
        rintro ⟨x, hx, _⟩
        simpa [hz] using hx.diag_pos (i := 0)
      · rw [sdpPrimalMargin_nonneg_iff]
        exact ⟨!₂[1], by simp, by simp [hz, Matrix.PosSemidef.zero],
          by norm_num [PiLp.inner_apply]⟩
    · apply le_antisymm
      · rw [← not_lt, sdpDualMargin_pos_iff]
        rintro ⟨x, hx⟩
        have h := hx.diag_pos (i := 0)
        norm_num [hz] at h
      · rw [sdpDualMargin_nonneg_iff]
        exact Or.inr ⟨!₂[1], by simp, by simp [hz, Matrix.PosSemidef.zero]⟩
  have hp : 0 < (u 0 s(0, 0)).val := by
    apply Nat.pos_of_ne_zero
    intro he
    apply hu
    funext i p
    rw [Subsingleton.elim i 0, Subsingleton.elim p s(0, 0)]
    exact Fin.ext he
  have hx : ((scalar u).adjoint (!₂[1])).toMatrix.PosDef := by
    simpa [scalar_adjoint] using
      (Matrix.PosDef.one (n := Fin 1) (R := ℝ)).smul (by exact_mod_cast hp :
        0 < ((u 0 s(0, 0)).val : ℝ))
  have h₁ : 0 < sdpPrimalMargin (scalar u) (!₂[-1]) :=
    (sdpPrimalMargin_pos_iff _ _).mpr ⟨!₂[1], hx, by norm_num [PiLp.inner_apply]⟩
  have h₂ : 0 < sdpDualMargin (scalar u) (-1) := by
    have hn : ‖(!₂[1] : E).ofLp‖ = 1 := by
      apply le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (by simp))
      simpa using norm_le_pi_norm (!₂[1] : E).ofLp 0
    refine lt_of_lt_of_le ?_ ((isGreatest_sdpDualMargin _ _).2 (Set.mem_image_of_mem _
      (x := ((0 : ℝ), (!₂[1] : E)))
        ⟨le_rfl, by rw [Prod.norm_def, norm_zero, hn, max_eq_right zero_le_one]⟩))
    simpa [SymmetricMatrix.minEigenvalue_pos_iff] using hx
  exact ⟨iff_of_false h₁.ne' hu, iff_of_false h₂.ne' hu⟩

theorem scalar_probability (W : ℕ) [NeZero W] :
    (𝔼 u : SymmetricGrid 1 1 W, if sdpPrimalMargin (scalar u) (!₂[-1]) = 0 then (1 : ℝ) else 0) =
      1 / W ∧
    (𝔼 u : SymmetricGrid 1 1 W, if sdpDualMargin (scalar u) (-1) = 0 then (1 : ℝ) else 0) =
      1 / W := by
  simp only [fun u => (scalar_zero_iff u).1, fun u => (scalar_zero_iff u).2, and_self]
  rw [expect_eq_sum_div_card, Fintype.sum_ite_eq', card_univ]
  simp [SymmetricGrid]

theorem full_zero_bound {n m : ℕ} [NeZero W] [NeZero n] [NeZero m]
    (base : Fin m → SymmetricMatrix (Fin n)) {b : EuclideanSpace ℝ (Fin m)}
    {c : SymmetricMatrix (Fin n)} (hb : b ≠ 0) (hc : ¬ c.toMatrix.PosSemidef) :
    (𝔼 u : SymmetricGrid n m W,
      if sdpPrimalMargin (rowMap (perturb base u)) b = 0 then (1 : ℝ) else 0) ≤ 2 * m * n / W ∧
    (𝔼 u : SymmetricGrid n m W,
      if sdpDualMargin (rowMap (perturb base u)) c = 0 then (1 : ℝ) else 0) ≤ 2 * m * n / W := by
  have ha := respectsShifts_perturb (W := W) base
  exact ⟨primal_margin_zero ha hb, dual_margin_zero ha hc⟩

theorem identity_zero_bound {n m : ℕ} [NeZero W] [NeZero n] [NeZero m]
    (base : Fin m → SymmetricMatrix (Fin n)) {b : EuclideanSpace ℝ (Fin m)}
    {c : SymmetricMatrix (Fin n)} (hb : b ≠ 0) (hc : ¬ c.toMatrix.PosSemidef) :
    (𝔼 u : SymmetricGrid 1 m W,
      if sdpPrimalMargin (rowMap (perturbIdentity base u)) b = 0 then (1 : ℝ) else 0) ≤ 2 * m / W ∧
    (𝔼 u : SymmetricGrid 1 m W,
      if sdpDualMargin (rowMap (perturbIdentity base u)) c = 0 then (1 : ℝ) else 0) ≤ 2 * m / W := by
  have ha := respectsShifts_perturbIdentity (W := W) base
  simpa using And.intro (primal_margin_zero ha hb) (dual_margin_zero ha hc)

end Optimlib.Examples.SDPGrid

#print axioms Optimlib.SymmetricMatrix.minEigenvalue_add_smul_one
#print axioms Optimlib.SymmetricMatrix.add_le_minEigenvalue_add
#print axioms Optimlib.SymmetricMatrix.mul_le_minEigenvalue_smul
#print axioms Optimlib.SymmetricGrid.BitIndex
#print axioms Optimlib.SymmetricGrid.bitEquiv
#print axioms Optimlib.SymmetricGrid.card_bitIndex
#print axioms Optimlib.SymmetricGrid.card
#print axioms Optimlib.SymmetricGrid.DiagonalShift
#print axioms Optimlib.SymmetricGrid.expect_le_of_diagonalShift
#print axioms Optimlib.exists_shift_of_abs_sdpPrimalMargin_le
#print axioms Optimlib.exists_shift_of_abs_sdpDualMargin_le
#print axioms Optimlib.SymmetricGrid.perturb
#print axioms Optimlib.SymmetricGrid.perturb_apply
#print axioms Optimlib.SymmetricGrid.perturbIdentity
#print axioms Optimlib.SymmetricGrid.RespectsShifts
#print axioms Optimlib.SymmetricGrid.respectsShifts_perturb
#print axioms Optimlib.SymmetricGrid.respectsShifts_perturbIdentity
#print axioms Optimlib.SymmetricGrid.primal_margin_small
#print axioms Optimlib.SymmetricGrid.dual_margin_small
#print axioms Optimlib.SymmetricGrid.primal_margin_zero
#print axioms Optimlib.SymmetricGrid.dual_margin_zero
#print axioms Optimlib.Examples.SDPGrid.scalar
#print axioms Optimlib.Examples.SDPGrid.scalar_zero_iff
#print axioms Optimlib.Examples.SDPGrid.scalar_probability
#print axioms Optimlib.Examples.SDPGrid.full_zero_bound
#print axioms Optimlib.Examples.SDPGrid.identity_zero_bound
