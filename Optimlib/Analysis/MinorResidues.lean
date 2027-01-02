module

public import Optimlib.Analysis.TotallyUnimodular
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix

/-- Tang and Lim, arXiv:2612.27844, proof of Lemma 12, p. 19. -/
theorem exists_minor_residues {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℤ) (hA : A.det ≠ 0) {t : ℕ} (ht : 0 < t) :
    ∃ s : Finset (κ → ℤ), s.card = t ^ Fintype.card κ * A.det.natAbs ∧
      ∀ q ∈ s, ∃ u : κ → ℝ, (∀ j, |u j| ≤ (t : ℝ)) ∧
        A.map (Int.castRingHom ℝ) *ᵥ u = integerPoint q := by
  let B := (t : ℤ) • A
  have hB : B.det ≠ 0 := by
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Int.ofNat_ne_zero.mpr ht.ne')) hA
  let N := B.mulVecLin.range
  let e := LinearEquiv.ofInjective B.mulVecLin (mulVec_injective_of_det_ne_zero hB)
  have hcard : B.det.natAbs = Nat.card ((κ → ℤ) ⧸ N) := by
    rw [← det_mulVecLin]
    exact Submodule.natAbs_det_equiv N e
  have : Finite ((κ → ℤ) ⧸ N) :=
    Nat.finite_of_card_ne_zero (hcard ▸ Int.natAbs_ne_zero.mpr hB)
  let := Fintype.ofFinite ((κ → ℤ) ⧸ N)
  let x (c : (κ → ℤ) ⧸ N) := (B.map (Int.castRingHom ℝ))⁻¹ *ᵥ integerPoint c.out
  let z (c : (κ → ℤ) ⧸ N) := fun j => ⌊x c j⌋
  let r (c : (κ → ℤ) ⧸ N) := c.out - B *ᵥ z c
  have hr : Function.LeftInverse N.mkQ r := by
    intro c
    dsimp only [r]
    rw [map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_out, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero N).mpr (show B *ᵥ z c ∈ N from ⟨z c, rfl⟩), sub_zero]
  refine ⟨Finset.univ.image r, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hr.injective, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← hcard, det_smul, Int.natAbs_mul, Int.natAbs_pow,
      Int.natAbs_natCast]
  intro q hq
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hq
  refine ⟨(t : ℝ) • (x c - integerPoint (z c)), ?_, ?_⟩
  · intro j
    change |(t : ℝ) * Int.fract (x c j)| ≤ t
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Int.fract_lt_one _).le
  have hmap : B.map (Int.castRingHom ℝ) = (t : ℝ) • A.map (Int.castRingHom ℝ) := by
    simpa only [map_natCast] using Matrix.map_smul' (Int.castRingHom ℝ) (t : ℤ) A (map_mul _)
  have hx : B.map (Int.castRingHom ℝ) *ᵥ x c = integerPoint c.out := by
    dsimp only [x]
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_intCast_ne_zero hB)),
      one_mulVec]
  rw [mulVec_smul, ← smul_mulVec, ← hmap, mulVec_sub, hx, ← integerPoint_mulVec]
  ext j
  simp [integerPoint, r]

end Optimlib.RationalSubspace
