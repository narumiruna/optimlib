module

public import Mathlib.Data.Finset.Sym
public import Optimlib.Cone.PositiveSemidefinite.Basic

@[expose] public section

set_option autoImplicit false

open Finset
open scoped RealInnerProductSpace

noncomputable section

namespace Optimlib.SymmetricMatrix

variable {ι : Type*}

def upper : SymmetricMatrix ι ≃ₗ[ℝ] EuclideanSpace ℝ (Sym2 ι) where
  toFun X := WithLp.toLp 2 (Sym2.lift ⟨X.toMatrix, fun i j => X.isSymm.apply j i⟩)
  invFun x := ofMatrix (Matrix.of fun i j => x s(i, j)) (by
    ext i j
    simp [Sym2.eq_swap (a := j) (b := i)])
  left_inv X := by ext i j; rfl
  right_inv x := PiLp.ext (Sym2.ind fun _ _ => rfl)
  map_add' X Y := PiLp.ext (Sym2.ind fun _ _ => rfl)
  map_smul' c X := PiLp.ext (Sym2.ind fun _ _ => rfl)

@[simp] theorem upper_apply (X : SymmetricMatrix ι) (i j : ι) :
    upper X s(i, j) = X.toMatrix i j := rfl

@[simp] theorem upper_symm_apply (x : EuclideanSpace ℝ (Sym2 ι)) (i j : ι) :
    (upper.symm x).toMatrix i j = x s(i, j) := rfl

variable [DecidableEq ι]

def coef : SymmetricMatrix ι ≃ₗ[ℝ] EuclideanSpace ℝ (Sym2 ι) :=
  let e := (EuclideanSpace.equiv (Sym2 ι) ℝ).toLinearEquiv
  let d := LinearEquiv.piCongrRight fun q : Sym2 ι =>
    LinearEquiv.smulOfNeZero ℝ ℝ (if q.IsDiag then 1 else 2) (by split <;> norm_num)
  upper.trans ((e.trans d).trans e.symm)

theorem coef_apply (Y : SymmetricMatrix ι) (q : Sym2 ι) :
    coef Y q = if q.IsDiag then upper Y q else 2 * upper Y q := by
  change (if q.IsDiag then (1 : ℝ) else 2) * upper Y q = _
  split <;> simp

@[simp] theorem coef_apply_mk (Y : SymmetricMatrix ι) (i j : ι) :
    coef Y s(i, j) = if i = j then Y.toMatrix i j else 2 * Y.toMatrix i j := by
  simp only [coef_apply, Sym2.mk_isDiag_iff, upper_apply]

@[simp] theorem coef_symm_apply (y : EuclideanSpace ℝ (Sym2 ι)) (i j : ι) :
    (coef.symm y).toMatrix i j = if i = j then y s(i, j) else y s(i, j) / 2 := by
  have h := coef_apply_mk (coef.symm y) i j
  rw [LinearEquiv.apply_symm_apply] at h
  split at h <;> simp [*]

variable [Fintype ι]

theorem inner_upper_coef (A Y : SymmetricMatrix ι) : ⟪upper A, coef Y⟫ = ⟪A, Y⟫ := by
  simp only [PiLp.inner_apply, Real.inner_apply, inner_eq_trace, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply]
  rw [← Fintype.sum_prod_type', ← sum_fiberwise univ Sym2.mk.uncurry]
  refine sum_congr rfl fun q _ => ?_
  induction q using Sym2.ind with
  | mk i j =>
    have hf : (univ.filter fun p : ι × ι => Sym2.mk.uncurry p = s(i, j)) = {(i, j), (j, i)} := by
      ext ⟨k, l⟩
      simp [Function.uncurry]
    rw [hf, upper_apply, coef_apply_mk]
    by_cases h : i = j
    · subst j; simp
    · rw [ite_eq_right h, sum_pair (by simp [h])]
      simp only [A.isSymm.apply i j, Y.isSymm.apply i j]
      ring

theorem inner_upper_coef_eq_trace (A Y : SymmetricMatrix ι) :
    ⟪upper A, coef Y⟫ = (A.toMatrix * Y.toMatrix).trace :=
  (inner_upper_coef A Y).trans (inner_eq_trace A Y)

theorem norm_le_norm_coef (Y : SymmetricMatrix ι) : ‖Y‖ ≤ ‖coef Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← inner_upper_coef Y Y]
  simp only [PiLp.inner_apply, Real.inner_apply]
  refine sum_le_sum fun q _ => ?_
  rw [coef_apply]
  split <;> nlinarith [sq_nonneg (upper Y q)]

theorem norm_coef_le (Y : SymmetricMatrix ι) : ‖coef Y‖ ≤ Real.sqrt 2 * ‖Y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← inner_upper_coef Y Y]
  simp only [PiLp.inner_apply, Real.inner_apply, mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [coef_apply]
  split <;> nlinarith [sq_nonneg (upper Y q)]

theorem norm_coef_symm_le (y : EuclideanSpace ℝ (Sym2 ι)) : ‖coef.symm y‖ ≤ ‖y‖ := by
  simpa only [LinearEquiv.apply_symm_apply] using norm_le_norm_coef (coef.symm y)

omit [DecidableEq ι] in
theorem one_div_sqrt_card_le_norm_of_trace_eq_one {Y : SymmetricMatrix ι}
    (hY : Y.toMatrix.trace = 1) : 1 / Real.sqrt (Fintype.card ι) ≤ ‖Y‖ := by
  classical
  have h : ‖(1 : SymmetricMatrix ι)‖ = Real.sqrt (Fintype.card ι) := by
    rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (norm_nonneg _),
      ← real_inner_self_eq_norm_sq, inner_eq_trace, toMatrix_one, Matrix.one_mul, Matrix.trace_one]
  apply div_le_of_le_mul₀ (Real.sqrt_nonneg _) (norm_nonneg _)
  simpa only [inner_eq_trace, toMatrix_one, Matrix.mul_one, hY, h] using real_inner_le_norm Y 1

theorem one_div_sqrt_card_le_norm_coef_of_trace_eq_one {Y : SymmetricMatrix ι}
    (hY : Y.toMatrix.trace = 1) : 1 / Real.sqrt (Fintype.card ι) ≤ ‖coef Y‖ :=
  (one_div_sqrt_card_le_norm_of_trace_eq_one hY).trans (norm_le_norm_coef Y)

omit [DecidableEq ι] in
theorem exists_one_div_card_le_diag_of_trace_eq_one {Y : SymmetricMatrix ι}
    (hY : Y.toMatrix.trace = 1) : ∃ i, 1 / (Fintype.card ι : ℝ) ≤ Y.toMatrix i i := by
  change ∑ i, Y.toMatrix i i = 1 at hY
  have hs := nonempty_of_sum_ne_zero (hY.trans_ne one_ne_zero)
  have h : ∑ _i : ι, 1 / (Fintype.card ι : ℝ) ≤ ∑ i, Y.toMatrix i i := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one_div, hY]
    exact div_self_le_one _
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le hs h
  exact ⟨i, hi⟩

omit [DecidableEq ι] in
theorem one_div_two_mul_card_le_diag_of_norm_sub_le {Y M : SymmetricMatrix ι} {i : ι}
    (hi : 1 / (Fintype.card ι : ℝ) ≤ Y.toMatrix i i)
    (h : ‖M - Y‖ ≤ 1 / (2 * (Fintype.card ι : ℝ))) :
    1 / (2 * (Fintype.card ι : ℝ)) ≤ M.toMatrix i i := by
  rw [mul_comm (2 : ℝ), div_mul_eq_div_div] at h ⊢
  have he := Matrix.norm_apply_le_frobenius_norm (M - Y).toMatrix i i
  rw [← norm_eq_frobenius, toMatrix_sub, Matrix.sub_apply, Real.norm_eq_abs] at he
  linarith [neg_le_of_abs_le (he.trans h)]

end Optimlib.SymmetricMatrix
