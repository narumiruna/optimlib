/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Fundamental
public import Optimlib.Cone.Symmetric.Squares

/-!
# Homogeneity of the cone of Jordan squares

The fundamental formula bounds the rank of `P(P(a)d)` for a primitive idempotent `d`.
The pairing with the unit then determines the sign of the only possible nonzero
spectral coefficient of `P(a)d`. This proves cone preservation even for singular `a`.
At interior points, the quadratic representations of square roots are invertible.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {prod : E → E → E} {e : E} {h : IsJordanProduct prod e} {d x y : E}

/-- The image of `P(P(a)d)` is contained in the line through `P(a)d`, possibly zero. -/
theorem Primitive.finrank_quadraticRepresentation_le_one (hd : h.Primitive d) (a : E) :
    Module.finrank ℝ
      (LinearMap.range (h.quadraticRepresentation (h.quadraticRepresentation a d))) ≤ 1 := by
  classical
  refine (Submodule.finrank_mono (t := Submodule.span ℝ {h.quadraticRepresentation a d}) ?_).trans ?_
  · rintro _ ⟨u, rfl⟩
    rw [h.fundamental_formula, mul_apply_eq_comp, mul_apply_eq_comp,
      hd.quadraticRepresentation_apply, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · simpa using finrank_span_le_card (R := ℝ) ({h.quadraticRepresentation a d} : Set E)

/-- Each nonzero spectral coefficient puts its idempotent in the range of `P(x)`.
Two distinct such idempotents cannot lie on one line. -/
theorem SpectralIdempotents.subsingleton_support_of_finrank_le_one {ι : Type*} [Fintype ι]
    {c : ι → E} {b : ι → ℝ} (hc : h.SpectralIdempotents c) (hx : x = ∑ i, b i • c i)
    (hr : Module.finrank ℝ (LinearMap.range (h.quadraticRepresentation x)) ≤ 1) :
    (Function.support b).Subsingleton := by
  classical
  let R := LinearMap.range (h.quadraticRepresentation x)
  have mem (i : ι) (hi : b i ≠ 0) : c i ∈ R := by
    apply (R.smul_mem_iff (mul_ne_zero hi hi)).mp
    refine ⟨c i, ?_⟩
    rw [hx]
    apply hc.quadraticRepresentation_jointPeirce b
    rw [hc.jointPeirce_diag, h.mem_peirce_one]
    exact hc.idem i
  intro i hi j hj
  by_contra hij
  have he : Submodule.span ℝ {c i} = R := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr (mem i hi))
    rw [finrank_span_singleton (hc.ne_zero i)]
    exact hr
  have hm := mem j hj
  rw [← he, Submodule.mem_span_singleton] at hm
  obtain ⟨t, ht⟩ := hm
  have hz := hc.orthogonal hij
  rw [← ht, h.smul_right, hc.idem, ht] at hz
  exact hc.ne_zero j hz

/-- The sign of the image of a primitive idempotent follows from `⟪P(a)d,e⟫ = ⟪d,a²⟫`. -/
theorem Primitive.quadraticRepresentation_mem_squareCone (hd : h.Primitive d) (a : E) :
    h.quadraticRepresentation a d ∈ h.squareCone := by
  obtain ⟨_, c, b, hc, hz⟩ := h.exists_spectralIdempotents (h.quadraticRepresentation a d)
  have hs := hc.subsingleton_support_of_finrank_le_one hz
    (hd.finrank_quadraticRepresentation_le_one a)
  have he : 0 ≤ ⟪h.quadraticRepresentation a d, e⟫ := by
    rw [h.quadraticRepresentation_isSymmetric a, h.quadraticRepresentation_apply_unit]
    exact h.mem_squareCone_iff_inner_nonneg.mp (h.mem_squareCone.mpr ⟨d, hd.idem⟩) a
  refine (h.mem_squareCone_iff_nonneg hc hz).mpr fun i => ?_
  by_cases hi : b i = 0
  · exact hi.ge
  have hzi : h.quadraticRepresentation a d = b i • c i := by
    refine hz.trans (Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_)
    intro j _ hji
    have hj : b j = 0 := by
      by_contra hj
      exact hji (hs (Function.mem_support.mpr hj) (Function.mem_support.mpr hi))
    rw [hj, zero_smul]
  have hci := h.inner_square_unit (c i)
  rw [hc.idem] at hci
  rwa [hzi, real_inner_smul_left, hci,
    mul_nonneg_iff_of_pos_right (pow_pos (norm_pos_iff.mpr (hc.ne_zero i)) 2)] at he

variable (h)

/-- Every quadratic representation preserves squares, with no sign or rank condition on `a`. -/
theorem quadraticRepresentation_mem_squareCone (a : E) (hx : x ∈ h.squareCone) :
    h.quadraticRepresentation a x ∈ h.squareCone := by
  obtain ⟨_, c, b, hc, he⟩ := h.exists_jordanFrame x
  have hb := (h.mem_squareCone_iff_nonneg hc.toSpectralIdempotents he).mp hx
  rw [he, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_smul]
  exact h.squareCone.smul_mem ((hc.primitive i).quadraticRepresentation_mem_squareCone a) (hb i)

/-- The whole image of the cone is contained in the cone, even if `P(a)` is singular. -/
theorem quadraticRepresentation_image_subset (a : E) :
    h.quadraticRepresentation a '' (h.squareCone : Set E) ⊆ h.squareCone :=
  Set.MapsTo.image_subset fun _ hx => h.quadraticRepresentation_mem_squareCone a hx

variable (hx : x ∈ interior (h.squareCone : Set E)) (hy : y ∈ interior (h.squareCone : Set E))

include hx in
/-- The spectral reciprocal of the square root gives the inverse of `P(√x)` on the interior. -/
theorem quadraticRepresentation_sqrt_inverse :
    let A := h.quadraticRepresentation (h.spectralMap Real.sqrt x)
    let B := h.quadraticRepresentation (h.spectralMap (·⁻¹) (h.spectralMap Real.sqrt x))
    B * A = 1 ∧ A * B = 1 := by
  obtain ⟨_, _, _, hc, he⟩ := h.exists_spectralIdempotents x
  have hp := (h.mem_interior_squareCone_iff_pos hc he).mp hx
  exact quadraticRepresentation_inverse hc (h.spectralMap_eq_sum Real.sqrt hc he)
    (fun i => Real.sqrt_ne_zero'.mpr (hp i))

/-- The linear equivalence `P(√x)` at an interior point `x`. -/
noncomputable def squareConeSqrtEquiv : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinearMap (h.quadraticRepresentation (h.spectralMap Real.sqrt x))
    (h.quadraticRepresentation (h.spectralMap (·⁻¹) (h.spectralMap Real.sqrt x)))
    (h.quadraticRepresentation_sqrt_inverse hx).2 (h.quadraticRepresentation_sqrt_inverse hx).1

/-- `P(√x)` takes the unit to `x`. -/
theorem squareConeSqrtEquiv_apply_unit : h.squareConeSqrtEquiv hx e = x :=
  (h.quadraticRepresentation_apply_unit _).trans (h.spectralMap_sqrt_sq (interior_subset hx))

/-- Transport between interior points by first sending `x` to the unit, then the unit to `y`. -/
noncomputable def squareConeEquiv : E ≃ₗ[ℝ] E :=
  (h.squareConeSqrtEquiv hx).symm.trans (h.squareConeSqrtEquiv hy)

/-- The transport is exactly `P(√y)P(x⁻¹ᐟ²)`. -/
theorem squareConeEquiv_apply (u : E) : h.squareConeEquiv hx hy u =
    h.quadraticRepresentation (h.spectralMap Real.sqrt y)
      (h.quadraticRepresentation (h.spectralMap (·⁻¹) (h.spectralMap Real.sqrt x)) u) := rfl

/-- Exchanging the points gives the inverse. -/
theorem squareConeEquiv_symm : (h.squareConeEquiv hx hy).symm = h.squareConeEquiv hy hx := rfl

/-- Transport preserves the entire closed cone in both directions. -/
theorem squareConeEquiv_image : h.squareConeEquiv hx hy '' (h.squareCone : Set E) = h.squareCone := by
  have hm {z w : E} (hz : z ∈ interior (h.squareCone : Set E))
      (hw : w ∈ interior (h.squareCone : Set E)) :
      Set.MapsTo (h.squareConeEquiv hz hw) h.squareCone h.squareCone := by
    intro u hu
    rw [h.squareConeEquiv_apply]
    exact h.quadraticRepresentation_mem_squareCone _ (h.quadraticRepresentation_mem_squareCone _ hu)
  exact ((h.squareConeEquiv hx hy).toEquiv.bijOn' (hm hx hy) (hm hy hx)).image_eq

/-- Transport carries the first interior point to the second one. -/
theorem squareConeEquiv_apply_self : h.squareConeEquiv hx hy x = y := by
  have he : (h.squareConeSqrtEquiv hx).symm x = e :=
    (h.squareConeSqrtEquiv hx).symm_apply_eq.mpr (h.squareConeSqrtEquiv_apply_unit hx).symm
  rw [squareConeEquiv, LinearEquiv.trans_apply, he, h.squareConeSqrtEquiv_apply_unit]

include hx hy in
/-- The linear automorphisms of the closed cone act transitively on its interior. -/
theorem squareCone_homogeneous :
    ∃ A : E ≃ₗ[ℝ] E, A '' (h.squareCone : Set E) = h.squareCone ∧ A x = y :=
  ⟨h.squareConeEquiv hx hy, h.squareConeEquiv_image hx hy, h.squareConeEquiv_apply_self hx hy⟩

end Optimlib.IsJordanProduct
