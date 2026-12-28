/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.MeritDerivative
public import Optimlib.Cone.SecondOrder.Tangent

/-!
# Explicit gradients of the Fischer–Burmeister merit

These are the origin, interior and singular cases of Chen and Tseng (2005),
Proposition 1(b). At the singular boundary the reflected root annihilates both
arguments, so no inverse is needed.
-/

public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)

/-- Inside the cone, squaring preserves and reflects strict feasibility. -/
theorem socSquare_mem_interior_iff_of_mem {z : V} (hz : z ∈ secondOrderCone E) :
    socSquare z ∈ interior K ↔ z ∈ interior K := by
  rw [mem_secondOrderCone] at hz
  rw [mem_interior_secondOrderCone, mem_interior_secondOrderCone, socSquare_snd,
    socSquare_fst, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) ((norm_nonneg _).trans hz))]
  constructor
  · intro h
    apply hz.lt_of_ne
    intro e
    rw [e] at h
    nlinarith
  · intro h
    nlinarith [sq_pos_of_pos (sub_pos.mpr h)]

/-- Multiplication by an interior point has trivial kernel: otherwise a nonzero
Jordan square would be complementary to an interior point. -/
theorem socJordanMul_isInvertible_of_mem_interior [FiniteDimensional ℝ E] {z : V}
    (hz : z ∈ interior K) : (socJordanMul z).IsInvertible := by
  have hi : Function.Injective (socJordanMul z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hs : socSquare v ≠ 0 := by
      intro h
      have he := socSquare_inner_socUnit v
      rw [h, inner_zero_left] at he
      exact (sq_pos_of_pos (norm_pos_iff.mpr hne)).ne he
    have hcomp : (z, socSquare v) ∈ socComplementaritySet E := by
      refine ⟨interior_subset hz, socSquare_mem v, ?_⟩
      rw [socSquare, ← socJordanProduct_inner, ← socJordanMul_apply, hv, inner_zero_left]
    have hz' := (mem_interior_secondOrderCone z).mp hz
    exact hz'.ne' (socComplementarity_boundary hcomp ((norm_nonneg _).trans_lt hz')
      (soc_pos_of_ne_zero (socSquare_mem v) hs)).1
  exact ⟨(LinearEquiv.ofInjectiveEndo (socJordanMul z).toLinearMap hi).toContinuousLinearEquiv,
    rfl⟩

private theorem socFBRoot_fst_pos {x y : V} (hne : (x, y) ≠ (0, 0)) :
    0 < (socFBRoot x y).fst := by
  apply soc_pos_of_ne_zero (socFBRoot_mem x y)
  intro he
  have hs := socFBRoot_norm_sq x y
  rw [he, norm_zero, zero_pow (by decide), eq_comm, add_eq_zero_iff_of_nonneg_left
    (sq_nonneg _) (sq_nonneg _), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero,
    norm_eq_zero] at hs
  exact hne (Prod.ext hs.1 hs.2)

private theorem socJordanProduct_socReflect_eq_zero {z : V} (hb : z.fst = ‖z.snd‖) :
    socJordanProduct z (socReflect z) = 0 := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (socJordanProduct z (socReflect z)).fst = 0
    rw [socJordanProduct_fst, real_inner_comm, socReflect_inner, real_inner_self_eq_norm_sq,
      hb, sq, sub_self]
  · change z.fst • -z.snd + z.fst • z.snd = 0
    rw [smul_neg, neg_add_cancel]

private theorem smul_of_socReflect_mul_eq_zero {z v : V} (hp : 0 < z.fst)
    (hb : z.fst = ‖z.snd‖) (hv : socJordanProduct v (socReflect z) = 0) :
    v = (v.fst / z.fst) • z ∧ ‖v.snd‖ = |v.fst| := by
  have hs : v.snd = (v.fst / z.fst) • z.snd := by
    have h := congrArg WithLp.snd hv
    change v.fst • -z.snd + z.fst • v.snd = 0 at h
    rw [smul_neg, neg_add_eq_zero] at h
    apply smul_right_injective E hp.ne'
    dsimp only
    rw [smul_smul, mul_div_cancel₀ _ hp.ne', h]
  refine ⟨WithLp.ofLp_injective 2 (Prod.ext (div_mul_cancel₀ v.fst hp.ne').symm hs), ?_⟩
  rw [hs, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hp, ← hb, div_mul_cancel₀ _ hp.ne']

/-- At a nonzero singular point both arguments are multiples of the cone square root.
The common denominator is positive. -/
theorem socFBRoot_of_notMem_interior {x y : V} (hne : (x, y) ≠ (0, 0))
    (h : socSquare x + socSquare y ∉ interior K) :
    0 < x.fst ^ 2 + y.fst ^ 2 ∧
    x = (x.fst / Real.sqrt (x.fst ^ 2 + y.fst ^ 2)) • socFBRoot x y ∧
    y = (y.fst / Real.sqrt (x.fst ^ 2 + y.fst ^ 2)) • socFBRoot x y := by
  have hz := socFBRoot_mem x y
  have hp := socFBRoot_fst_pos hne
  rw [← socSquare_socFBRoot, socSquare_mem_interior_iff_of_mem hz,
    mem_interior_secondOrderCone, not_lt] at h
  have hb := h.antisymm ((mem_secondOrderCone _).mp hz)
  -- The reflected root lies in the kernel of both multiplications by Lemma 5.
  have hxy := socJordanProduct_norm_sq_add_le hz (socSquare_socFBRoot x y)
    (socReflect (socFBRoot x y))
  rw [socJordanProduct_socReflect_eq_zero hb, norm_zero, zero_pow (by decide)] at hxy
  have hx := (le_add_of_nonneg_right (sq_nonneg _)).trans hxy
  have hy := (le_add_of_nonneg_left (sq_nonneg _)).trans hxy
  obtain ⟨hx', hxnorm⟩ := smul_of_socReflect_mul_eq_zero hp hb
    (norm_eq_zero.mp ((sq_nonpos_iff _).mp hx))
  obtain ⟨hy', hynorm⟩ := smul_of_socReflect_mul_eq_zero hp hb
    (norm_eq_zero.mp ((sq_nonpos_iff _).mp hy))
  have hs := congrArg WithLp.fst (socSquare_socFBRoot x y)
  rw [WithLp.add_fst, socSquare_fst, socSquare_fst, socSquare_fst, ← hb, hxnorm,
    hynorm, sq_abs, sq_abs] at hs
  have he : x.fst ^ 2 + y.fst ^ 2 = (socFBRoot x y).fst ^ 2 := by linarith only [hs]
  rw [he, Real.sqrt_sq hp.le]
  exact ⟨sq_pos_of_pos hp, hx', hy'⟩

variable [FiniteDimensional ℝ E]

/-- Both partial gradients vanish at the origin. -/
theorem socFBGrad_zero_zero : socFBGradX (0 : V) 0 = 0 ∧ socFBGradY (0 : V) 0 = 0 := by
  have hφ : socFischerBurmeister (0 : V) 0 = 0 :=
    (socFischerBurmeister_eq_zero_iff _ _).mpr
      ⟨zero_mem _, zero_mem _, inner_zero_left _⟩
  simp [socFBGradX, socFBGradY, hφ, socJordanProduct_comm (0 : V), ← socJordanMul_apply]

/-- Chen and Tseng (2005), equation (21): the interior formula uses the inverse
of Jordan multiplication by the cone square root. -/
theorem socFBGrad_of_mem_interior {x y : V} (h : socSquare x + socSquare y ∈ interior K) :
    socFBGradX x y =
      socJordanMul x ((socJordanMul (socFBRoot x y)).inverse (socFischerBurmeister x y)) -
        socFischerBurmeister x y ∧
    socFBGradY x y =
      socJordanMul y ((socJordanMul (socFBRoot x y)).inverse (socFischerBurmeister x y)) -
        socFischerBurmeister x y := by
  rw [← socSquare_socFBRoot, socSquare_mem_interior_iff_of_mem (socFBRoot_mem x y)] at h
  have hi := socJordanMul_isInvertible_of_mem_interior h
  have he : (socJordanMul (socFBRoot x y)).inverse (socFischerBurmeister x y) =
      socFBAux x y := hi.inverse_apply_eq.mpr (socFBAux_spec x y).1.symm
  rw [he]
  exact ⟨rfl, rfl⟩

/-- Chen and Tseng (2005), equations (22)–(23): on the nonzero singular boundary,
the gradients are scalar multiples of the residual. -/
theorem socFBGrad_of_notMem_interior {x y : V} (hne : (x, y) ≠ (0, 0))
    (h : socSquare x + socSquare y ∉ interior K) :
    socFBGradX x y =
      (x.fst / Real.sqrt (x.fst ^ 2 + y.fst ^ 2) - 1) • socFischerBurmeister x y ∧
    socFBGradY x y =
      (y.fst / Real.sqrt (x.fst ^ 2 + y.fst ^ 2) - 1) • socFischerBurmeister x y := by
  obtain ⟨_, hx, hy⟩ := socFBRoot_of_notMem_interior hne h
  have he (v : V) (c : ℝ) (hv : v = c • socFBRoot x y) :
      socJordanProduct v (socFBAux x y) - socFischerBurmeister x y =
        (c - 1) • socFischerBurmeister x y := by
    rw [hv, socJordanProduct_smul_left, (socFBAux_spec x y).1, sub_smul, one_smul]
  exact ⟨he x _ hx, he y _ hy⟩

end

end Optimlib
