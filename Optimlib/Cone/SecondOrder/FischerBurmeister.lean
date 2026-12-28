/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Projection

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The spectral square root. On the cone it gives the unique square root in the cone. -/
def socJordanSqrt (x : V) : V := socSpectralMap Real.sqrt x

/-- The vector-valued Fischer–Burmeister function of Chen and Tseng (2005), equations (10)–(11). -/
def socFischerBurmeister (x y : V) : V :=
  socJordanSqrt (socSquare x + socSquare y) - (x + y)

/-- Orthogonal points in the second-order cone have zero Jordan product. -/
theorem socJordanProduct_eq_zero_of_inner_eq_zero {x y : V}
    (hx : x ∈ secondOrderCone E) (hy : y ∈ secondOrderCone E) (h : ⟪x, y⟫ = 0) :
    socJordanProduct x y = 0 := by
  rw [← socJordanProduct_fst] at h
  change x.fst * y.fst + ⟪x.snd, y.snd⟫ = 0 at h
  apply WithLp.ofLp_injective
  apply Prod.ext
  · exact h
  · change x.fst • y.snd + y.fst • x.snd = 0
    rw [mem_secondOrderCone] at hx hy
    have hx' := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hx)).mpr hx
    have hy' := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans hy)).mpr hy
    apply norm_eq_zero.mp
    apply (sq_nonpos_iff _).mp
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, eq_neg_of_add_eq_zero_right h]
    linarith only [mul_le_mul_of_nonneg_left hx' (sq_nonneg y.fst),
      mul_le_mul_of_nonneg_left hy' (sq_nonneg x.fst)]

theorem socJordanSqrt_mem (x : V) : socJordanSqrt x ∈ secondOrderCone E :=
  socSpectralMap_mem Real.sqrt Real.sqrt_nonneg x

/-- Squaring the spectral square root discards the negative spectral values. -/
theorem socSquare_socJordanSqrt_eq_socPosPart (x : V) :
    socSquare (socJordanSqrt x) = socPosPart x := by
  rw [← socSpectralMap_sq, socJordanSqrt, socSpectralMap_comp]
  simp only [Function.comp_def, Real.sq_sqrt', socPosPart]

theorem socSquare_socJordanSqrt {x : V} (hx : x ∈ secondOrderCone E) :
    socSquare (socJordanSqrt x) = x := by
  rw [socSquare_socJordanSqrt_eq_socPosPart, socPosPart_of_mem hx]

/-- Taking the square root after squaring gives the spectral absolute value. -/
theorem socJordanSqrt_socSquare (x : V) :
    socJordanSqrt (socSquare x) = socPosPart x + socNegPart x := by
  rw [socJordanSqrt, ← socSpectralMap_sq, socSpectralMap_comp, socPosPart, socNegPart]
  simp only [socSpectralMap, Function.comp_apply, Real.sqrt_sq_eq_abs,
    ← max_zero_add_max_neg_zero_eq_abs_self, add_smul]
  exact add_add_add_comm _ _ _ _

theorem socJordanSqrt_socSquare_of_mem {x : V} (hx : x ∈ secondOrderCone E) :
    socJordanSqrt (socSquare x) = x := by
  rw [socJordanSqrt_socSquare, socPosPart_of_mem hx, socNegPart_of_mem hx, add_zero]

/-- Any square root in the cone is the spectral square root. -/
theorem socJordanSqrt_unique {x y : V} (hy : y ∈ secondOrderCone E) (h : socSquare y = x) :
    socJordanSqrt x = y := by
  rw [← h, socJordanSqrt_socSquare_of_mem hy]

/-- The Fischer–Burmeister function vanishes precisely at complementary pairs in the cone. -/
theorem socFischerBurmeister_eq_zero_iff (x y : V) :
    socFischerBurmeister x y = 0 ↔
      x ∈ secondOrderCone E ∧ y ∈ secondOrderCone E ∧ ⟪x, y⟫ = 0 := by
  rw [socFischerBurmeister, sub_eq_zero]
  constructor
  · intro h
    have hsq := socSquare_socJordanSqrt (add_mem (socSquare_mem x) (socSquare_mem y))
    rw [h, socSquare_add, add_eq_left, smul_eq_zero] at hsq
    have hxy := hsq.resolve_left (two_ne_zero : (2 : ℝ) ≠ 0)
    -- Recover x and y as the positive and negative parts of x - y.
    have hsum := socJordanSqrt_socSquare (x - y)
    rw [socSquare_sub, hxy, smul_zero, sub_zero, h] at hsum
    have hdiff := socPosPart_sub_socNegPart (x - y)
    have hxx := congrArg₂ (· + ·) hsum hdiff.symm
    rw [add_add_sub_cancel, add_add_sub_cancel, ← two_smul ℝ, ← two_smul ℝ] at hxx
    have hx := smul_right_injective V (two_ne_zero : (2 : ℝ) ≠ 0) hxx
    rw [← hx] at hsum
    have hy := add_left_cancel hsum
    refine ⟨hx.symm ▸ socPosPart_mem (x - y), hy.symm ▸ socNegPart_mem (x - y), ?_⟩
    rw [← socJordanProduct_fst, hxy, WithLp.zero_fst]
  · rintro ⟨hx, hy, h⟩
    apply socJordanSqrt_unique (add_mem hx hy)
    rw [socSquare_add, socJordanProduct_eq_zero_of_inner_eq_zero hx hy h, smul_zero, add_zero]

/-- Equivalently, projecting the difference onto the cone recovers the first input. -/
theorem socFischerBurmeister_eq_zero_iff_projection [CompleteSpace E] (x y : V) :
    socFischerBurmeister x y = 0 ↔ coneProjection (secondOrderCone E) (x - y) = x := by
  rw [socFischerBurmeister_eq_zero_iff, secondOrderCone_projection_sub_eq_iff]

end

end Optimlib
