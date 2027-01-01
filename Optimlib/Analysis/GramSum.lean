module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Optimlib.Analysis.ShiftedRow

@[expose] public section

set_option autoImplicit false

namespace Optimlib.RationalSubspace

open Matrix

variable {s a : ℕ}

private def tailRows (M : Matrix (Fin (a + 1)) (Fin s) ℝ) : Matrix (Fin a) (Fin s) ℝ :=
  M.submatrix Fin.succ id

private theorem gram_tailRows (M : Matrix (Fin (a + 1)) (Fin s) ℝ) :
    1 + Mᵀ * M = 1 + (tailRows M)ᵀ * tailRows M + vecMulVec (M 0) (M 0) := by
  rw [add_assoc]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.add_apply, transpose_apply,
    tailRows, submatrix_apply, id_eq, vecMulVec_apply]
  exact add_comm _ _

private theorem gram_posSemidef (N : Matrix (Fin a) (Fin s) ℝ) : (Nᵀ * N).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self N

theorem one_le_det_one_add_gram (M : Matrix (Fin a) (Fin s) ℝ) :
    1 ≤ (1 + Mᵀ * M).det := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hS := PosDef.one.add_posSemidef (gram_posSemidef (tailRows M))
    have hq : 0 ≤ M 0 ⬝ᵥ ((1 + (tailRows M)ᵀ * tailRows M)⁻¹ *ᵥ M 0) := by
      simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (M 0)
    rw [gram_tailRows, det_add_vecMulVec hS]
    exact one_le_mul_of_one_le_of_one_le (ih _) (le_add_of_nonneg_right hq)

private theorem gram_fiber_le (N : Matrix (Fin a) (Fin s) ℝ) (v : Fin s → ℝ)
    (U : Finset (Matrix (Fin (a + 1)) (Fin s) ℝ))
    (htail : ∀ M ∈ U, tailRows M = N)
    (hfirst : ∀ M ∈ U, ∃ z : Fin s → ℤ, M 0 = v + integerPoint z)
    {α B : ℝ}
    (hrow : ∀ Z : Finset (Fin s → ℤ),
      (∑ z ∈ Z, (1 + (v + integerPoint z) ⬝ᵥ ((1 + Nᵀ * N)⁻¹ *ᵥ (v + integerPoint z))) ^ α)
        ≤ Real.sqrt (1 + Nᵀ * N).det * B) :
    (∑ M ∈ U, (1 + Mᵀ * M).det ^ α) ≤ (1 + Nᵀ * N).det ^ (α + 1 / 2) * B := by
  classical
  choose! z hz using hfirst
  have hinj : Set.InjOn z ↑U := by
    intro M hM P hP he
    ext i j
    cases i using Fin.cases with
    | zero => rw [hz M hM, hz P hP, he]
    | succ i => exact congrArg (fun Q => Q i j) ((htail M hM).trans (htail P hP).symm)
  let S := 1 + Nᵀ * N
  have hS : S.PosDef := PosDef.one.add_posSemidef (gram_posSemidef N)
  have h := hrow (U.image z)
  rw [Finset.sum_image hinj] at h
  rw [Real.rpow_add hS.det_pos, ← Real.sqrt_eq_rpow, mul_assoc]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h
    (Real.rpow_nonneg hS.det_pos.le _))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have hq : 0 ≤ M 0 ⬝ᵥ (S⁻¹ *ᵥ M 0) := by
    simpa only [star_trivial] using hS.inv.posSemidef.dotProduct_mulVec_nonneg (M 0)
  rw [gram_tailRows, htail M hM, det_add_vecMulVec hS, ← hz M hM,
    Real.mul_rpow hS.det_pos.le (add_nonneg zero_le_one hq)]

theorem exists_gram_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a : ℕ) (v : Fin a → Fin s → ℝ)
      (T : Finset (Matrix (Fin a) (Fin s) ℝ)),
      (∀ M ∈ T, ∀ i, ∃ z : Fin s → ℤ, M i = v i + integerPoint z) →
      (∑ M ∈ T, (1 + Mᵀ * M).det ^ (-(((s : ℝ) + a - 1 / 2) / 2))) ≤ C := by
  classical
  obtain ⟨C, c, hC, hc, hrow⟩ := exists_shifted_row_bound.{0}
  refine ⟨Real.exp (C * (1 / (1 - Real.exp (-c)))), Real.exp_pos _, ?_⟩
  intro s a v T hT
  have hgeom : ∑ i ∈ Finset.range a, Real.exp (-c) ^ i ≤ 1 / (1 - Real.exp (-c)) := by
    rw [le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))),
      geom_sum_mul_neg]
    exact sub_le_self _ (by positivity)
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hgeom hC.le))
  clear hgeom
  induction a with
  | zero =>
    simp
    exact_mod_cast Finset.card_le_one_of_subsingleton T
  | succ a ih =>
    have hmap : ∀ M ∈ T, tailRows M ∈ T.image tailRows := fun M hM =>
      Finset.mem_image_of_mem _ hM
    have htail := ih (v ∘ Fin.succ) (T.image tailRows) (by
      intro N hN i
      obtain ⟨M, hM, rfl⟩ := Finset.mem_image.mp hN
      exact hT M hM i.succ)
    have hfactor : 1 + C * Real.exp (-c * ((s + a : ℕ) : ℝ)) ≤
        Real.exp (C * Real.exp (-c) ^ a) := by
      rw [add_comm]
      refine le_trans (add_le_add_left ?_ _) (Real.add_one_le_exp _)
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [← Real.exp_natCast_mul, Real.exp_le_exp, mul_comm (a : ℝ)]
      exact mul_le_mul_of_nonpos_left (by exact_mod_cast Nat.le_add_left a s) (neg_nonpos.mpr hc.le)
    rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    refine le_trans ?_ (mul_le_mul htail hfactor (by positivity) (Real.exp_pos _).le)
    rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_mul]
    refine Finset.sum_le_sum fun N _ => ?_
    have hN : (1 + Nᵀ * N - 1).PosSemidef := by
      rw [add_sub_cancel_left]
      exact gram_posSemidef N
    have he : -(((s : ℝ) + ↑(a + 1) - 1 / 2) / 2) = -(((s + a : ℕ) : ℝ) / 2 + 1 / 4) := by
      push_cast
      ring
    have he' : -(((s : ℝ) + a - 1 / 2) / 2) = -(((s + a : ℕ) : ℝ) / 2 + 1 / 4) + 1 / 2 := by
      push_cast
      ring
    rw [he, he']
    exact gram_fiber_le N (v 0) _ (fun M hM => (Finset.mem_filter.mp hM).2)
      (fun M hM => hT M (Finset.mem_filter.mp hM).1 0)
      (hrow (Fin s) (s + a) (by simp) _ hN (v 0))

theorem exists_gram_tsum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s a : ℕ) (v : Fin a → Fin s → ℝ),
      let w := fun M : {M : Matrix (Fin a) (Fin s) ℝ // ∀ i, ∃ z, M i = v i + integerPoint z} =>
        (1 + M.valᵀ * M.val).det ^ (-(((s : ℝ) + a - 1 / 2) / 2))
      Summable w ∧ (∑' M, w M) ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_gram_bound
  refine ⟨C, hC, ?_⟩
  intro s a v w
  have hw : 0 ≤ w := fun M => Real.rpow_nonneg
    (zero_le_one.trans (one_le_det_one_add_gram M.val)) _
  have hT (T : Finset _) : ∑ M ∈ T, w M ≤ C := by
    let e := Function.Embedding.subtype (fun M : Matrix (Fin a) (Fin s) ℝ =>
      ∀ i, ∃ z, M i = v i + integerPoint z)
    have hU := h s a v (T.map e) (by
      intro M hM
      obtain ⟨N, _, rfl⟩ := Finset.mem_map.mp hM
      exact N.property)
    rw [Finset.sum_map] at hU
    exact hU
  exact ⟨summable_of_sum_le hw hT, Real.tsum_le_of_sum_le hw hT⟩

end Optimlib.RationalSubspace
