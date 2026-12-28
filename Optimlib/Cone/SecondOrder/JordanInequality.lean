/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.JordanProduct

public section

open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The Gram determinant measures the squared area spanned by the two vector coordinates. -/
private noncomputable def gramDet (u v : E) : ℝ := ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2

private theorem gramDet_nonneg (u v : E) : 0 ≤ gramDet u v := by
  unfold gramDet
  rw [sub_nonneg, ← mul_pow, sq_le_sq, abs_of_nonneg (by positivity : 0 ≤ ‖u‖ * ‖v‖)]
  exact abs_real_inner_le_norm u v

private theorem jordan_norm_sq (x v : V) :
    ‖socJordanProduct x v‖ ^ 2 = ⟪socSquare x, socSquare v⟫ - gramDet x.snd v.snd := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, socJordanProduct_snd,
    norm_add_sq_real, WithLp.prod_inner_apply]
  change (x.fst * v.fst + ⟪x.snd, v.snd⟫) ^ 2 + _ =
    (⟪(socSquare x).fst, (socSquare v).fst⟫ + ⟪(socSquare x).snd, (socSquare v).snd⟫) - _
  simp only [gramDet, Real.inner_apply, socSquare_fst, socSquare_snd, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm v.snd x.snd, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- A scaled orthogonal change of coordinates on the pair of vectors. -/
private theorem norm_sq_pair {a b c : ℝ} {u v w : E} (h : c • w = a • u + b • v) :
    c ^ 2 * ‖w‖ ^ 2 + ‖b • u - a • v‖ ^ 2 = (a ^ 2 + b ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  rw [← sq_abs c, ← Real.norm_eq_abs, ← mul_pow, ← norm_smul, h, norm_add_sq_real,
    norm_sub_sq_real]
  simp only [real_inner_smul_left, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs]
  ring

private theorem gramDet_pair {a b c : ℝ} {u v w : E} (h : c • w = a • u + b • v) (d : E) :
    c ^ 2 * gramDet w d + gramDet (b • u - a • v) d =
      (a ^ 2 + b ^ 2) * (gramDet u d + gramDet v d) := by
  have hi := congrArg (fun x => ⟪x, d⟫) h
  simp only [inner_add_left, real_inner_smul_left] at hi
  simp only [gramDet, inner_sub_left, real_inner_smul_left]
  linarith only [congrArg (fun t => t ^ 2) hi, congrArg (· * ‖d‖ ^ 2) (norm_sq_pair h)]

private theorem fst_sq_bound {x y z : V} (hz : z ∈ secondOrderCone E)
    (he : socSquare z = socSquare x + socSquare y)
    (hs : z.fst • z.snd = x.fst • x.snd + y.fst • y.snd) :
    x.fst ^ 2 + y.fst ^ 2 ≤ z.fst ^ 2 := by
  have hf := congrArg (fun t : V => t.fst) he
  simp only [WithLp.add_fst, socSquare_fst] at hf
  have hsum : ‖x.snd‖ ^ 2 + ‖y.snd‖ ^ 2 =
      z.fst ^ 2 + ‖z.snd‖ ^ 2 - (x.fst ^ 2 + y.fst ^ 2) := by linarith only [hf]
  have h := norm_sq_pair hs
  rw [hsum] at h
  -- The sum of the two scalar squares lies between the two squared coordinates of z.
  by_contra! hlt
  have hz' := pow_le_pow_left₀ (norm_nonneg _) ((mem_secondOrderCone z).mp hz) 2
  linarith only [h, sq_nonneg ‖y.fst • x.snd - x.fst • y.snd‖,
    mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (hz'.trans_lt hlt))]

/-- Chen and Tseng (2005), Lemma 5, for a cone square root of a sum of two squares. -/
theorem socJordanProduct_norm_sq_add_le {x y z : V} (hz : z ∈ secondOrderCone E)
    (he : socSquare z = socSquare x + socSquare y) (v : V) :
    ‖socJordanProduct x v‖ ^ 2 + ‖socJordanProduct y v‖ ^ 2 ≤ ‖socJordanProduct z v‖ ^ 2 := by
  rw [jordan_norm_sq, jordan_norm_sq, jordan_norm_sq, he, inner_add_left, sub_add_sub_comm]
  apply sub_le_sub_left
  have hxy := add_nonneg (gramDet_nonneg x.snd v.snd) (gramDet_nonneg y.snd v.snd)
  by_cases h : z.fst = 0
  · have hz0 := norm_le_zero_iff.mp (((mem_secondOrderCone z).mp hz).trans_eq h)
    simpa [hz0, gramDet] using hxy
  have hs : z.fst • z.snd = x.fst • x.snd + y.fst • y.snd := by
    apply smul_right_injective E (two_ne_zero : (2 : ℝ) ≠ 0)
    simpa only [WithLp.add_snd, socSquare_snd, mul_smul, smul_add] using
      congrArg (fun t : V => t.snd) he
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fst_sq_bound hz he hs) hxy)
  rw [← gramDet_pair hs]
  exact le_add_of_nonneg_right (gramDet_nonneg _ _)

end Optimlib
