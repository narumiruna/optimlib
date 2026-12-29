/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Quadratic

/-!
# Jordan spectral multiplicities, rank, trace and determinant

Two primitive idempotents with nonzero inner product have the same norm. Thus
normalized inner products count primitive components even when the given inner
product is not the trace pairing. Applied to each spectral idempotent, this
count gives frame-independent multiplicities.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e)

/-- The quadratic form of `P(x)` at `y` is symmetric in `x` and `y`. -/
theorem inner_quadraticRepresentation_comm (x y : E) :
    ⟪h.quadraticRepresentation x y, y⟫ = ⟪h.quadraticRepresentation y x, x⟫ := by
  simp only [quadraticRepresentation_eq, LinearMap.sub_apply, LinearMap.smul_apply,
    mul_apply_eq_comp, inner_sub_left, real_inner_smul_left]
  rw [h.leftMul_isSymmetric x, h.leftMul_isSymmetric y]
  simp only [leftMul_apply]
  rw [h.comm y x, h.inner (prod x x), h.inner (prod y y), real_inner_comm (prod x x)]

variable [FiniteDimensional ℝ E] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {c : ι → E} {d : κ → E} {a : ι → ℝ} {b : κ → ℝ} {x : E}

section Multiplicities

variable {h}

/-- Primitive idempotents need not be unit vectors, but nonorthogonal ones have equal norm. -/
theorem Primitive.norm_eq_of_inner_ne_zero {u v : E} (hu : h.Primitive u) (hv : h.Primitive v)
    (hne : ⟪u, v⟫ ≠ 0) : ‖u‖ = ‖v‖ := by
  have he := h.inner_quadraticRepresentation_comm u v
  rw [hu.quadraticRepresentation_apply, hv.quadraticRepresentation_apply,
    real_inner_smul_left, real_inner_smul_left, real_inner_comm u v] at he
  have hcross := (div_eq_div_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.ne_zero))
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv.ne_zero))).mp (mul_right_cancel₀ hne he)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (mul_left_cancel₀ hne hcross.symm)

/-- Each primitive idempotent has total normalized overlap one with any frame. -/
theorem JordanFrame.sum_inner_div_norm_sq (hc : h.JordanFrame c) {u : E} (hu : h.Primitive u) :
    ∑ i, ⟪u, c i⟫ / ‖c i‖ ^ 2 = 1 := by
  calc
    _ = ∑ i, ⟪u, c i⟫ / ‖u‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases he : ⟪u, c i⟫ = 0
      · simp [he]
      · rw [hu.norm_eq_of_inner_ne_zero (hc.primitive i) he]
    _ = 1 := by
      have he := h.inner_square_unit u
      rw [hu.idem] at he
      rw [← Finset.sum_div, ← inner_sum, hc.sum_eq, he,
        div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.ne_zero))]

private theorem JordanFrame.sum_inner_eq_sum (hc : h.JordanFrame c) (hd : h.JordanFrame d)
    (b : κ → ℝ) : ∑ i, ⟪∑ j, b j • d j, c i⟫ / ‖c i‖ ^ 2 = ∑ j, b j := by
  simp only [sum_inner, real_inner_smul_left, Finset.sum_div, mul_div_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, hc.sum_inner_div_norm_sq (hd.primitive j), mul_one]

/-- Two frame expansions of one element have the same coefficients with multiplicities. -/
theorem JordanFrame.spectrum_eq (hc : h.JordanFrame c) (hd : h.JordanFrame d)
    (hab : ∑ i, a i • c i = ∑ j, b j • d j) :
    Finset.univ.val.map a = Finset.univ.val.map b := by
  refine Multiset.ext.mpr fun t => ?_
  apply Nat.cast_injective (R := ℝ)
  let f : ℝ → ℝ := fun s => if t = s then 1 else 0
  have he := hc.toSpectralIdempotents.spectralSum_eq hd.toSpectralIdempotents hab f
  have hsum := hc.sum_inner_eq_sum hc (fun i => f (a i))
  rw [he, hc.sum_inner_eq_sum hd] at hsum
  simpa only [Multiset.count_map, ← Finset.filter_val, Finset.card_val, f, Finset.sum_boole]
    using hsum.symm

end Multiplicities

/-- The multiset of Jordan eigenvalues, with one entry per primitive frame member. -/
noncomputable def jordanSpectrum (x : E) : Multiset ℝ :=
  Finset.univ.val.map (h.exists_jordanFrame x).choose_spec.choose_spec.choose

/-- The rank of the algebra, including rank zero for the zero space. -/
noncomputable def jordanRank : ℕ := (h.jordanSpectrum e).card

/-- The sum of the Jordan eigenvalues, counted with multiplicity. -/
noncomputable def jordanTrace (x : E) : ℝ := (h.jordanSpectrum x).sum

/-- The product of the Jordan eigenvalues, counted with multiplicity. -/
noncomputable def jordanDet (x : E) : ℝ := (h.jordanSpectrum x).prod

/-- Compute the full multiset in any frame representing `x`. -/
theorem JordanFrame.jordanSpectrum_eq {h : IsJordanProduct prod e} (hc : h.JordanFrame c)
    (hx : x = ∑ i, a i • c i) : h.jordanSpectrum x = Finset.univ.val.map a := by
  have H := (h.exists_jordanFrame x).choose_spec.choose_spec.choose_spec
  exact H.1.spectrum_eq hc (H.2.symm.trans hx)

/-- Every Jordan frame has as many members as the rank of the algebra. -/
theorem JordanFrame.jordanRank_eq {h : IsJordanProduct prod e} (hc : h.JordanFrame c) :
    h.jordanRank = Fintype.card ι := by
  have he : e = ∑ i, (1 : ℝ) • c i := by simpa only [one_smul] using hc.sum_eq.symm
  rw [jordanRank, hc.jordanSpectrum_eq he, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- The cardinality of a Jordan frame is independent of the frame. -/
theorem frame_card_eq (hc : h.JordanFrame c) (hd : h.JordanFrame d) :
    Fintype.card ι = Fintype.card κ := hc.jordanRank_eq.symm.trans hd.jordanRank_eq

variable {h}

/-- Compute the trace by summing the coefficients in a frame expansion. -/
theorem JordanFrame.jordanTrace_eq_sum (hc : h.JordanFrame c) (hx : x = ∑ i, a i • c i) :
    h.jordanTrace x = ∑ i, a i := by
  rw [jordanTrace, hc.jordanSpectrum_eq hx, Finset.sum_eq_multiset_sum]

/-- Compute the determinant by multiplying the coefficients in a frame expansion. -/
theorem JordanFrame.jordanDet_eq_prod (hc : h.JordanFrame c) (hx : x = ∑ i, a i • c i) :
    h.jordanDet x = ∏ i, a i := by
  rw [jordanDet, hc.jordanSpectrum_eq hx, Finset.prod_eq_multiset_prod]

/-- Any fixed frame computes the trace by normalized inner products, even if `x`
does not lie in the span of that frame. -/
theorem JordanFrame.jordanTrace_eq_sum_inner (hc : h.JordanFrame c) (x : E) :
    h.jordanTrace x = ∑ i, ⟪x, c i⟫ / ‖c i‖ ^ 2 := by
  obtain ⟨_, _, a, hd, hx⟩ := h.exists_jordanFrame x
  rw [hd.jordanTrace_eq_sum hx, hx, hc.sum_inner_eq_sum hd]

end Optimlib.IsJordanProduct
