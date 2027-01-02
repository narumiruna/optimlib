module

public import Optimlib.Analysis.TranslationProjection
import Optimlib.Analysis.IntegralCover
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Optimlib.TranslationCount

open Module
open scoped RealInnerProductSpace

variable {ι : Type*} [Fintype ι] {E : Submodule ℝ (ι → ℝ)}

local notation "X" => EuclideanSpace ℝ ι
local notation "Z" => WithLp 2 ((EuclideanSpace ℝ ι) × ℝ)

private def embed (ι : Type*) [Fintype ι] : (ι → ℤ) →ₗ[ℤ] EuclideanSpace ℝ ι :=
  ((EuclideanSpace.equiv ι ℝ).symm.toLinearMap.restrictScalars ℤ).comp
    ((Int.castAddHom ℝ).toIntLinearMap.compLeft ι)

private theorem cover {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →L[ℝ] X)
    (hmin : ∀ z : ι → ℤ, (∃ w : V, ⟪embed ι z, A w⟫ ≠ 0) →
      ∃ v : V, v ≠ 0 ∧ ‖v‖ ≤ |⟪embed ι z, A v⟫|)
    (x : V) : ∃ y : V, ‖x - y‖ ≤ (finrank ℝ V : ℝ) ^ 2 ∧ ∀ i, ∃ k : ℤ, A y i = k := by
  classical
  let f := (A.adjoint.toLinearMap.restrictScalars ℤ).comp (embed ι)
  have h (w : V) (hw : w ∈ f.range) (hne : w ≠ 0) : 1 ≤ ‖w‖ := by
    obtain ⟨z, rfl⟩ := hw
    have hn : ⟪embed ι z, A (f z)⟫ ≠ 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left]
      exact inner_self_ne_zero.mpr hne
    obtain ⟨v, hv, hl⟩ := hmin z ⟨_, hn⟩
    rw [← ContinuousLinearMap.adjoint_inner_left] at hl
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hv)
    rw [one_mul]
    exact hl.trans (abs_real_inner_le_norm _ _)
  obtain ⟨y, he, hy⟩ := exists_integral_approximation f.range h x
  refine ⟨y, he, fun i => ?_⟩
  have hi : embed ι (Pi.single i 1) = EuclideanSpace.single i (1 : ℝ) := by
    ext j
    change (((Pi.single i (1 : ℤ) : ι → ℤ) j : ℤ) : ℝ) = _
    by_cases h : j = i <;> simp [h]
  obtain ⟨k, hk⟩ := hy _ (LinearMap.mem_range_self f (Pi.single i 1))
  change ⟪y, A.adjoint (embed ι _)⟫ = _ at hk
  rw [ContinuousLinearMap.adjoint_inner_right, hi, EuclideanSpace.inner_single_right] at hk
  exact ⟨k, by simpa using hk⟩

private theorem cover_image {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (V : Submodule ℝ X) (J : V →ₗ[ℝ] U) (hj : Function.Injective J)
    (hmin : ∀ z : ι → ℤ, (∃ w : V, ⟪embed ι z, w.val⟫ ≠ 0) →
      ∃ v : V, v ≠ 0 ∧ ‖J v‖ ≤ |⟪embed ι z, v.val⟫|)
    (x : V) : ∃ y : V, (∀ i, ∃ k : ℤ, y.val i = k) ∧
      ‖J (x - y)‖ ≤ (Fintype.card ι : ℝ) ^ 2 := by
  let f := LinearEquiv.ofInjective J hj
  let A : J.range →L[ℝ] X := LinearMap.toContinuousLinearMap
    (V.subtype.comp f.symm.toLinearMap)
  have h (z : ι → ℤ) (hne : ∃ w : J.range, ⟪embed ι z, A w⟫ ≠ 0) :
      ∃ v : J.range, v ≠ 0 ∧ ‖v‖ ≤ |⟪embed ι z, A v⟫| := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨v, hv, ht⟩ := hmin z ⟨f.symm w, hw⟩
    refine ⟨f v, f.map_ne_zero_iff.mpr hv, ?_⟩
    have hA : A (f v) = v.val := congrArg Subtype.val (f.symm_apply_apply v)
    rw [hA]
    exact ht
  obtain ⟨y, hy, hi⟩ := cover A h (f x)
  have hcard : finrank ℝ J.range ≤ Fintype.card ι :=
    J.finrank_range_le.trans (V.finrank_le.trans_eq finrank_euclideanSpace)
  refine ⟨f.symm y, hi, ?_⟩
  have he := hy.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) 2)
  change ‖f (x - f.symm y)‖ ≤ _
  rwa [map_sub, f.apply_symm_apply]

/-- Tang and Lim, arXiv:2612.27844, Appendix C.1–C.2, covering in the two Euclidean norms. -/
theorem weighted_cover {a : X} {r s : ℝ} (hr : 0 < r) (hs : 0 ≤ s)
    (hsep : ∀ z : ι → ℤ, integerPoint z ∉ E → ∃ v : X, residual E v = v ∧ v ≠ 0 ∧
      r * ‖v‖ + s * |⟪a, v⟫| ≤ |⟪WithLp.toLp 2 (integerPoint z), v⟫|)
    {x : X} (hx : residual E x = x) :
    ∃ y : X, residual E y = y ∧ (∀ i, ∃ k : ℤ, y i = k) ∧
      r * ‖x - y‖ ≤ (Fintype.card ι : ℝ) ^ 2 ∧
      s * |⟪a, x - y⟫| ≤ (Fintype.card ι : ℝ) ^ 2 := by
  let V := (E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap)ᗮ
  let J : V →ₗ[ℝ] Z := (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap.comp
    ((r • V.subtype).prod (s • ((innerₗ _ a).comp V.subtype)))
  have hj : Function.Injective J := by
    intro u v he
    have h : r • u.val = r • v.val := congrArg (fun w : Z => w.fst) he
    exact Subtype.ext (smul_right_injective _ hr.ne' h)
  have hmin (z : ι → ℤ) (hne : ∃ w : V, ⟪embed ι z, w.val⟫ ≠ 0) :
      ∃ v : V, v ≠ 0 ∧ ‖J v‖ ≤ |⟪embed ι z, v.val⟫| := by
    have hz : integerPoint z ∉ E := by
      intro h
      obtain ⟨w, hw⟩ := hne
      exact hw (Submodule.inner_right_of_mem_orthogonal
        (show embed ι z ∈ E.map (EuclideanSpace.equiv ι ℝ).symm.toLinearMap from ⟨_, h, rfl⟩)
        w.property)
    obtain ⟨v, hv, hv', ht⟩ := hsep z hz
    let w : V := ⟨v, Submodule.starProjection_eq_self_iff.mp hv⟩
    refine ⟨w, fun h => hv' (congrArg Subtype.val h), ?_⟩
    have hnorm : ‖J w‖ ≤ r * ‖v‖ + s * |⟪a,v⟫| := by
      apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change ‖r • v‖ ^ 2 + ‖s * ⟪a,v⟫‖ ^ 2 ≤ _
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_of_nonneg hs]
      nlinarith only [mul_nonneg (mul_nonneg hr.le (norm_nonneg v))
        (mul_nonneg hs (abs_nonneg ⟪a,v⟫))]
    exact hnorm.trans ht
  let u : V := ⟨x, Submodule.starProjection_eq_self_iff.mp hx⟩
  obtain ⟨y, hi, he⟩ := cover_image V J hj hmin u
  refine ⟨y.val, Submodule.starProjection_eq_self_iff.mpr y.property, hi, ?_, ?_⟩
  · have hl := (WithLp.norm_fst_le _ _).trans he
    change ‖r • (x - y.val)‖ ≤ _ at hl
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hl
  · have hl := (WithLp.norm_snd_le _ _).trans he
    change ‖s * ⟪a, x - y.val⟫‖ ≤ _ at hl
    rwa [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs] at hl

end Optimlib.TranslationCount
