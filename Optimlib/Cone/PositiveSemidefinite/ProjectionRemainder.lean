/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.PositiveSemidefinite.AbsDerivative

/-!
# Uniform quadratic remainder for the spectral absolute value

Compare eigenframes at a fixed `X` and a nonsingular `Y`. Each overlap between
an eigenvector of `Y` and one of `X`, multiplied by their eigenvalue difference,
is an entry of `Y - X` in mixed coordinates. In a divided difference away from
zero we subtract the intercept of the chord, using orthogonality. Near zero we
keep the homogeneous formula: zero eigenvalues of `X` contribute nothing and
both overlaps with nonzero eigenvalues are small. Only `X` needs a fixed scale.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Filter Matrix Topology
open scoped Matrix.Norms.Frobenius

namespace Optimlib

open SymmetricMatrix

private theorem exists_spectral_scale {ι : Type*} [Finite ι] (d : ι → ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k, d k ≠ 0 → 2 * δ ≤ |d k| := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ k, d k ≠ 0 → 2 * δ ≤ |d k| := by
    refine eventually_all.mpr fun k => ?_
    by_cases hk : d k = 0
    · exact Eventually.of_forall fun _ h => (h hk).elim
    filter_upwards [(eventually_lt_nhds (half_pos (abs_pos.mpr hk))).filter_mono
      nhdsWithin_le_nhds] with δ hδ
    intro _
    linarith
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and h).exists

/-- A common shift for the whole sum over the fixed spectrum. On a diagonal
entry it vanishes by homogeneity, and off the diagonal its total weight is zero. -/
private def chordShift (δ a b : ℝ) : ℝ :=
  if δ ≤ |a| + |b| then |a| - absDD a b * a else 0

private theorem absDD_mul_self (a : ℝ) : absDD a a * a = |a| := by
  rw [absDD_self]
  rcases lt_trichotomy a 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · rw [h, mul_zero, abs_zero]
  · rw [Real.sign_of_pos h, abs_of_pos h, one_mul]

private theorem chordShift_self (δ a : ℝ) : chordShift δ a a = 0 := by
  rw [chordShift, absDD_mul_self, sub_self, ite_self]

/-- After shifting, the numerator is a difference of two products of increments. -/
private theorem chord_error_le {a b x : ℝ} (ha : a ≠ 0) :
    |(|a| - absDD a b * a + absDD a b * x - |x|)| * (|a| + |b|) ≤
      2 * (|a - x| * |b - x|) := by
  have hp := add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
  have he : (|a| - absDD a b * a + absDD a b * x - |x|) * (|a| + |b|) =
      (|a| - |x|) * (|b| - |x|) - (a - x) * (b - x) := by
    rw [absDD_eq (.inl ha)]
    field_simp
    linear_combination sq_abs a - sq_abs x
  conv_lhs => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul, he, two_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add_left (mul_le_mul (abs_abs_sub_abs_le_abs_sub _ _)
    (abs_abs_sub_abs_le_abs_sub _ _) (abs_nonneg _) (abs_nonneg _)) _

private theorem near_zero_error_le {δ a b x : ℝ} (ha : a ≠ 0) (hs : |a| + |b| < δ)
    (hx : x ≠ 0 → 2 * δ ≤ |x|) :
    |(absDD a b * x - |x|)| * δ ≤ 4 * (|a - x| * |b - x|) := by
  by_cases hz : x = 0
  · rw [hz, abs_zero, mul_zero, sub_zero, abs_zero, zero_mul]
    positivity
  have hq : |absDD a b| ≤ 1 := by
    have hp := add_pos_of_pos_of_nonneg (abs_pos.mpr ha) (abs_nonneg b)
    rw [absDD_eq (.inl ha), abs_div, abs_of_pos hp, div_le_one hp]
    exact abs_add_le _ _
  have hr : |(absDD a b * x - |x|)| ≤ 2 * |x| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_abs, abs_mul, two_mul]
    exact add_le_add_left (mul_le_of_le_one_left (abs_nonneg _) hq) _
  have h₁ : |x| ≤ 2 * |a - x| := by
    linarith [hx hz, abs_nonneg b, abs_sub_abs_le_abs_sub x a, abs_sub_comm x a]
  have h₂ : δ ≤ |b - x| := by
    linarith [hx hz, abs_nonneg a, abs_sub_abs_le_abs_sub x b, abs_sub_comm x b]
  have h₀ : 0 ≤ δ := (add_nonneg (abs_nonneg a) (abs_nonneg b)).trans hs.le
  calc
    _ ≤ (2 * (2 * |a - x|)) * |b - x| :=
      mul_le_mul (hr.trans (by gcongr)) h₂ h₀ (by positivity)
    _ = _ := by ring

private theorem shifted_error_le {δ a b x : ℝ} (hδ : 0 < δ) (ha : a ≠ 0)
    (hx : x ≠ 0 → 2 * δ ≤ |x|) :
    |(chordShift δ a b + absDD a b * x - |x|)| ≤ (4 / δ) * (|a - x| * |b - x|) := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ, chordShift]
  split
  next hs =>
    refine (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans ?_
    exact (chord_error_le ha).trans (by gcongr; norm_num)
  next hs =>
    rw [zero_add]
    exact near_zero_error_le ha (lt_of_not_ge hs) hx

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {X Y : SymmetricMatrix ι} {U V : Matrix.unitaryGroup ι ℝ} {d μ : ι → ℝ}

private theorem mixed_norm (U V : Matrix.unitaryGroup ι ℝ) (A : Matrix ι ι ℝ) :
    ‖star U.val * A * V.val‖ = ‖A‖ := by
  have hf (B : Matrix ι ι ℝ) : ‖B‖ ^ 2 = (B * star B).trace :=
    frobenius_norm_sq_eq_trace B
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hf, hf, star_mul, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ V.val, V.property.2, Matrix.mul_one, star_mul, star_star,
    ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc _ _ A,
    U.property.2, Matrix.one_mul]

private theorem inFrame_mul_overlap (U V : Matrix.unitaryGroup ι ℝ) (Y : SymmetricMatrix ι) :
    (inFrame U Y).toMatrix * (star U.val * V.val) = star U.val * Y.toMatrix * V.val := by
  rw [toMatrix_inFrame, ← Matrix.mul_assoc, Matrix.mul_assoc _ U.val, U.property.2, Matrix.mul_one]

private theorem overlap_mul_inFrame (U V : Matrix.unitaryGroup ι ℝ) (X : SymmetricMatrix ι) :
    (star U.val * V.val) * (inFrame V X).toMatrix = star U.val * X.toMatrix * V.val := by
  rw [toMatrix_inFrame, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ V.val,
    V.property.2, Matrix.mul_one]

/-- An overlap times the eigenvalue difference is a mixed-frame entry of the
perturbation. The bound does not require either eigenvalue to be simple. -/
theorem spectral_overlap_le (hU : (inFrame U Y).toMatrix = diagonal μ)
    (hV : (inFrame V X).toMatrix = diagonal d) (i k : ι) :
    |(μ i - d k) * (star U.val * V.val) i k| ≤ ‖Y - X‖ := by
  have h := Matrix.norm_apply_le_frobenius_norm
    (star U.val * (Y - X).toMatrix * V.val) i k
  rw [mixed_norm, ← norm_eq_frobenius, Real.norm_eq_abs, toMatrix_sub, Matrix.mul_sub,
    Matrix.sub_mul, ← inFrame_mul_overlap, ← overlap_mul_inFrame, hU, hV, Matrix.sub_apply,
    diagonal_mul, mul_diagonal, mul_comm _ (d k), ← sub_mul] at h
  exact h

private theorem frame_entry (U : Matrix.unitaryGroup ι ℝ)
    (hV : (inFrame V X).toMatrix = diagonal d) :
    (inFrame U X).toMatrix =
      (star U.val * V.val) * diagonal d * star (star U.val * V.val) := by
  rw [← hV, overlap_mul_inFrame, star_mul, star_star, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ V.val, V.property.2, Matrix.mul_one, toMatrix_inFrame]

private theorem frame_sum (U : Matrix.unitaryGroup ι ℝ)
    (hV : (inFrame V X).toMatrix = diagonal d) (i j : ι) :
    (inFrame U X).toMatrix i j = ∑ k, d k *
      ((star U.val * V.val) i k * (star U.val * V.val) j k) := by
  rw [frame_entry U hV, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_diagonal, Matrix.star_apply, star_trivial]
  ring

private theorem sum_overlap (U V : Matrix.unitaryGroup ι ℝ) (i j : ι) :
    ∑ k, (star U.val * V.val) i k * (star U.val * V.val) j k =
      (1 : Matrix ι ι ℝ) i j := by
  have hV : (inFrame V 1).toMatrix = diagonal fun _ => 1 := by simp
  simpa only [one_mul, inFrame_apply_one, toMatrix_one] using (frame_sum U hV i j).symm

private theorem fderiv_spectralAbs_self (hU : (inFrame U Y).toMatrix = diagonal μ)
    (hY : DifferentiableAt ℝ spectralAbs Y) :
    fderiv ℝ spectralAbs Y Y = Y.spectralAbs := by
  apply (inFrame U).injective
  ext i j
  rw [inFrame_fderiv_spectralAbs hU hY, hU, inFrame_spectralAbs hU]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, diagonal_apply_eq, absDD_mul_self]
  · simp [hij]

private theorem remainder_entry (hU : (inFrame U Y).toMatrix = diagonal μ)
    (hV : (inFrame V X).toMatrix = diagonal d) (hY : DifferentiableAt ℝ spectralAbs Y)
    (δ : ℝ) (i j : ι) :
    (inFrame U (Y.spectralAbs - X.spectralAbs - fderiv ℝ spectralAbs Y (Y - X))).toMatrix i j =
      ∑ k, (chordShift δ (μ i) (μ j) + absDD (μ i) (μ j) * d k - |d k|) *
        ((star U.val * V.val) i k * (star U.val * V.val) j k) := by
  have hshift : chordShift δ (μ i) (μ j) *
      (∑ k, (star U.val * V.val) i k * (star U.val * V.val) j k) = 0 := by
    rw [sum_overlap, Matrix.one_apply]
    split
    next h => rw [h, chordShift_self, zero_mul]
    next => rw [mul_zero]
  rw [map_sub (fderiv ℝ spectralAbs Y), fderiv_spectralAbs_self hU hY, sub_sub_sub_cancel_left,
    map_sub, toMatrix_sub, Matrix.sub_apply, inFrame_fderiv_spectralAbs hU hY,
    frame_sum U hV, frame_sum U (inFrame_spectralAbs hV)]
  simp only [sub_mul, add_mul, mul_assoc, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hshift, zero_add]

private theorem remainder_summand_le {δ a b x p q M : ℝ} (hδ : 0 < δ) (ha : a ≠ 0)
    (hx : x ≠ 0 → 2 * δ ≤ |x|) (hp : |(a - x) * p| ≤ M) (hq : |(b - x) * q| ≤ M) :
    |(chordShift δ a b + absDD a b * x - |x|) * (p * q)| ≤ 4 / δ * M ^ 2 := by
  rw [abs_mul]
  calc
    _ ≤ 4 / δ * (|a - x| * |b - x|) * |p * q| :=
      mul_le_mul_of_nonneg_right (shifted_error_le hδ ha hx) (abs_nonneg _)
    _ = 4 / δ * (|(a - x) * p| * |(b - x) * q|) := by
      rw [abs_mul, abs_mul, abs_mul]
      ring
    _ ≤ _ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hp hq (abs_nonneg _)
        ((abs_nonneg _).trans hp)) (by positivity)

private theorem remainder_frobenius_le (hU : (inFrame U Y).toMatrix = diagonal μ)
    (hV : (inFrame V X).toMatrix = diagonal d) (hY : DifferentiableAt ℝ spectralAbs Y)
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ k, d k ≠ 0 → 2 * δ ≤ |d k|) :
    ‖Y.spectralAbs - X.spectralAbs - fderiv ℝ spectralAbs Y (Y - X)‖ ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι * (4 / δ * ‖Y - X‖ ^ 2)) := by
  rw [← (inFrame U).norm_map, norm_eq_frobenius]
  refine (frobenius_norm_le_sqrt_card_mul_norm _).trans ?_
  rw [Real.sqrt_mul_self (by positivity)]
  refine mul_le_mul_of_nonneg_left ((Matrix.norm_le_iff (by positivity)).mpr ?_) (by positivity)
  intro i j
  rw [Real.norm_eq_abs, remainder_entry hU hV hY δ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ]
  refine Finset.sum_le_card_nsmul _ _ _ fun k _ => ?_
  exact remainder_summand_le hδ ((differentiableAt_spectralAbs_iff_of_frame hU).mp hY i)
    (hd k) (spectral_overlap_le hU hV i k) (spectral_overlap_le hU hV j k)

/-- A single quadratic bound at a fixed base point works for *all* nonsingular
endpoints. It does not depend on gaps in the perturbed spectrum. The base may
have a kernel, repeated roots, or even an empty spectrum. -/
theorem spectralAbs_quadratic_remainder (X : SymmetricMatrix ι) :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : SymmetricMatrix ι, Y.toMatrix.det ≠ 0 →
      ‖Y.spectralAbs - X.spectralAbs - fderiv ℝ spectralAbs Y (Y - X)‖ ≤ C * ‖Y - X‖ ^ 2 := by
  obtain ⟨δ, hδ, hd⟩ := exists_spectral_scale X.isHermitian.eigenvalues
  refine ⟨(Fintype.card ι : ℝ) * (Fintype.card ι * (4 / δ)) + 1, by positivity, ?_⟩
  intro Y hY
  refine (remainder_frobenius_le Y.inFrame_eigenvectorUnitary X.inFrame_eigenvectorUnitary
    ((differentiableAt_spectralAbs_iff_det_ne_zero Y).mpr hY) hδ hd).trans ?_
  rw [add_mul, mul_assoc, mul_assoc]
  exact le_add_of_nonneg_right (by positivity)

end Optimlib
