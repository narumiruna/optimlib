/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Convex.Intrinsic
public import Optimlib.Cone.Farkas
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Affine constraints on a convex domain

Homogenization gives affine Farkas certificates, including for polyhedra with empty
interior. Separation in the direction space of the domain then converts finite
lower bounds into Lagrangian bounds without requiring primal attainment.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.Mixed

variable {X κ τ : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [Fintype κ] [Fintype τ]

/-- A finite system of weak affine inequalities and affine equalities. -/
def polyhedron (B : X →L[ℝ] EuclideanSpace ℝ κ) (d : EuclideanSpace ℝ κ)
    (A : X →L[ℝ] EuclideanSpace ℝ τ) (b : EuclideanSpace ℝ τ) : Set X :=
  {x | B x ≤ d ∧ A x = b}

variable {B : X →L[ℝ] EuclideanSpace ℝ κ} {d : EuclideanSpace ℝ κ}
  {A : X →L[ℝ] EuclideanSpace ℝ τ} {b : EuclideanSpace ℝ τ}

omit [Fintype κ] [Fintype τ] in
theorem convex_polyhedron : Convex ℝ (polyhedron B d A b) := by
  intro x hx y hy r s hr hs hrs
  constructor
  · rw [map_add, map_smul, map_smul]
    exact fun i => convex_Iic (𝕜 := ℝ) (d i) (hx.1 i) (hy.1 i) hr hs hrs
  · rw [map_add, map_smul, map_smul, hx.2, hy.2, ← add_smul, hrs, one_smul]

omit [Fintype κ] [Fintype τ] in

/-- At height zero use a ray from a feasible point. At positive height rescale
into the original polyhedron. -/
private theorem homogenize {a : X} {β : ℝ} (hne : (polyhedron B d A b).Nonempty)
    (h : ∀ x ∈ polyhedron B d A b, ⟪a, x⟫ ≤ β) {x : X} {t : ℝ} (ht : 0 ≤ t)
    (hi : B x ≤ t • d) (he : A x = t • b) : ⟪a, x⟫ ≤ t * β := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_smul] at hi he
    rw [zero_mul]
    obtain ⟨z, hz⟩ := hne
    by_contra! hpos
    let r := (β - ⟪a, z⟫ + 1) / ⟪a, x⟫
    have hr : 0 ≤ r := div_nonneg (by linarith [h z hz]) hpos.le
    have hx : z + r • x ∈ polyhedron B d A b := by
      constructor
      · rw [map_add, map_smul]
        exact fun i => (add_le_of_nonpos_right
          (mul_nonpos_of_nonneg_of_nonpos hr (hi i))).trans (hz.1 i)
      · rw [map_add, map_smul, he, smul_zero, add_zero, hz.2]
    have hh := h _ hx
    rw [inner_add_right, real_inner_smul_right,
      show r * ⟪a, x⟫ = β - ⟪a, z⟫ + 1 from div_mul_cancel₀ _ hpos.ne'] at hh
    linarith
  · have hx : t⁻¹ • x ∈ polyhedron B d A b := by
      constructor
      · rw [map_smul]
        intro i
        exact (inv_mul_le_iff₀ ht).mpr (hi i)
      · rw [map_smul, he, inv_smul_smul₀ ht.ne']
    simpa only [real_inner_smul_right, inv_mul_le_iff₀ ht] using h _ hx

variable [FiniteDimensional ℝ X]

/-- A valid affine inequality on a nonempty polyhedron is a nonnegative
combination of inequality rows, a free combination of equality rows and slack. -/
theorem affine_farkas {a : X} {β : ℝ} (hne : (polyhedron B d A b).Nonempty)
    (h : ∀ x ∈ polyhedron B d A b, ⟪a, x⟫ ≤ β) :
    ∃ μ ν, 0 ≤ μ ∧ B.adjoint μ + A.adjoint ν = a ∧ ⟪μ, d⟫ + ⟪ν, b⟫ ≤ β := by
  let C : WithLp 2 (X × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (κ ⊕ τ ⊕ τ ⊕ Unit) :=
    { toFun := fun p => WithLp.toLp 2 (Sum.elim
        (p.snd • d - B p.fst).ofLp (Sum.elim (p.snd • b - A p.fst).ofLp
          (Sum.elim (A p.fst - p.snd • b).ofLp (fun _ => p.snd))))
      map_add' := by
        intro p q
        ext (i | j | j | k) <;> simp [add_smul] <;> ring
      map_smul' := by
        intro r p
        ext (i | j | j | k) <;> simp <;> ring }
  have hs : ∃ c, 0 ≤ c ∧ C.toContinuousLinearMap.adjoint c = WithLp.toLp 2 (-a, β) := by
    apply (farkas_iff _ _).mpr
    intro p hp
    rw [ContinuousLinearMap.adjoint_adjoint] at hp
    have hi : B p.fst ≤ p.snd • d :=
      sub_nonneg.mp (show 0 ≤ p.snd • d - B p.fst from fun i => hp (.inl i))
    have he : A p.fst = p.snd • b := le_antisymm
      (sub_nonneg.mp (show 0 ≤ p.snd • b - A p.fst from fun j => hp (.inr (.inl j))))
      (sub_nonneg.mp (show 0 ≤ A p.fst - p.snd • b from fun j => hp (.inr (.inr (.inl j)))))
    rw [WithLp.prod_inner_apply]
    change 0 ≤ ⟪-a, p.fst⟫ + ⟪β, p.snd⟫
    rw [inner_neg_left, Real.inner_apply, mul_comm, neg_add_eq_sub, sub_nonneg]
    exact homogenize hne h (hp (.inr (.inr (.inr ())))) hi he
  obtain ⟨c, hc, he⟩ := hs
  let μ : EuclideanSpace ℝ κ := WithLp.toLp 2 fun i => c (.inl i)
  let ν : EuclideanSpace ℝ τ := WithLp.toLp 2 fun j =>
    c (.inr (.inl j)) - c (.inr (.inr (.inl j)))
  let r := c (.inr (.inr (.inr ())))
  have hid (x : X) (t : ℝ) :
      ⟪μ, t • d - B x⟫ + ⟪ν, t • b - A x⟫ + r * t = -⟪a, x⟫ + β * t := by
    have hh := congrArg (fun y => ⟪y, WithLp.toLp 2 (x, t)⟫) he
    rw [C.toContinuousLinearMap.adjoint_inner_left, WithLp.prod_inner_apply] at hh
    change ⟪c, C (WithLp.toLp 2 (x, t))⟫ = ⟪-a, x⟫ + ⟪β, t⟫ at hh
    rw [inner_neg_left, Real.inner_apply] at hh
    refine Eq.trans ?_ hh
    simp [C, μ, ν, r, PiLp.inner_apply, Fintype.sum_sum_type, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    ring
  refine ⟨μ, ν, fun i => hc (.inl i), ?_, ?_⟩
  · apply ext_inner_right ℝ
    intro x
    rw [inner_add_left, B.adjoint_inner_left, A.adjoint_inner_left]
    have hx := hid x 0
    simp [inner_neg_right] at hx
    linarith
  · have hr : 0 ≤ r := hc _
    have hb := hid 0 1
    simp at hb
    linarith

variable {D : Set X} {f : X → ℝ} {p : ℝ}

/-- In full-dimensional coordinates the interior of the epigraph contains a
point over the feasible origin. This rules out a vertical separating hyperplane. -/
private theorem exists_affine_support {P : Set X} (hf : ConvexOn ℝ D f) (hP : Convex ℝ P)
    (hD : (0 : X) ∈ interior D) (h₀ : (0 : X) ∈ P) (hp : ∀ x ∈ D ∩ P, p ≤ f x) :
    ∃ a : X, ∃ β : ℝ, (∀ y ∈ P, ⟪a, y⟫ ≤ β) ∧ ∀ x ∈ D, p ≤ f x + ⟪a, x⟫ - β := by
  let E := {z : X × ℝ | z.1 ∈ D ∧ f z.1 ≤ z.2}
  let T := P ×ˢ Set.Iio p
  have he : Convex ℝ E := hf.convex_epigraph
  have hint : ((0 : X), f 0 + 1) ∈ interior E := by
    have hc : ContinuousAt f 0 :=
      (hf.continuousOn_interior 0 hD).continuousAt (isOpen_interior.mem_nhds hD)
    rw [mem_interior_iff_mem_nhds]
    have h₁ : ContinuousAt (fun z : X × ℝ => f z.1) (0, f 0 + 1) :=
      hc.comp (f := Prod.fst) (x := ((0 : X), f 0 + 1)) continuousAt_fst
    have h₂ : ContinuousAt (fun z : X × ℝ => z.2) (0, f 0 + 1) := continuousAt_snd
    filter_upwards [continuousAt_fst (mem_interior_iff_mem_nhds.mp hD),
      h₁.eventually_lt h₂ (lt_add_one _)] with z hz ht
    exact ⟨hz, ht.le⟩
  have hd : Disjoint (interior E) T := by
    apply Set.disjoint_left.mpr
    intro z hz ht
    obtain ⟨hx, hfz⟩ := interior_subset hz
    exact not_lt.mpr ((hp _ ⟨hx, ht.1⟩).trans hfz) ht.2
  obtain ⟨F, c, hE, hT⟩ := geometric_hahn_banach_open he.interior isOpen_interior
    (hP.prod (convex_Iio p)) hd
  have hl (x : X) (hx : x ∈ D) : F (x, f x) ≤ c := by
    apply closure_minimal (fun z hz => (hE z hz).le) (isClosed_Iic.preimage F.continuous)
    rw [he.closure_interior_eq_closure_of_nonempty_interior ⟨_, hint⟩]
    exact subset_closure (show (x, f x) ∈ E from ⟨hx, le_rfl⟩)
  have hr (y : X) (hy : y ∈ P) : c ≤ F (y, p) := by
    apply closure_minimal (fun z hz => hT z hz) (isClosed_Ici.preimage F.continuous)
    rw [closure_prod_eq, closure_Iio]
    exact ⟨subset_closure hy, le_rfl⟩
  let s := -F (0, 1)
  let v := (InnerProductSpace.toDual ℝ X).symm (F.comp (ContinuousLinearMap.inl ℝ X ℝ))
  have hF (x : X) (t : ℝ) : F (x, t) = ⟪v, x⟫ - t * s := by
    rw [show (x, t) = (x, (0 : ℝ)) + t • ((0 : X), (1 : ℝ)) by simp,
      map_add, map_smul, InnerProductSpace.toDual_symm_apply]
    simp [s]
  have hs : 0 < s := by
    have ht := (hE _ hint).trans_le (hr _ h₀)
    rw [hF, hF, inner_zero_right, sub_lt_sub_iff_left, ← sub_pos, ← sub_mul] at ht
    exact pos_of_mul_pos_right ht (sub_nonneg.mpr
      ((hp 0 ⟨interior_subset hD, h₀⟩).trans (lt_add_one _).le))
  refine ⟨-(s⁻¹ • v), -(c / s) - p, ?_, ?_⟩
  · intro y hy
    have ht := hr y hy
    rw [hF] at ht
    rw [inner_neg_left, real_inner_smul_left, ← div_eq_inv_mul]
    field_simp
    linarith
  · intro x hx
    have ht := hl x hx
    rw [hF] at ht
    rw [inner_neg_left, real_inner_smul_left, ← div_eq_inv_mul]
    field_simp
    linarith

/-- If a polyhedron meets the intrinsic interior of a convex domain, every
finite lower bound on their intersection extends to the domain after adding
affine constraint terms. The bound need not be attained. -/
theorem exists_affine_multipliers (hf : ConvexOn ℝ D f)
    (hs : ∃ x ∈ intrinsicInterior ℝ D, x ∈ polyhedron B d A b)
    (hp : ∀ x ∈ D ∩ polyhedron B d A b, p ≤ f x) :
    ∃ μ ν, 0 ≤ μ ∧ ∀ x ∈ D, p ≤ f x + ⟪μ, B x - d⟫ + ⟪ν, A x - b⟫ := by
  obtain ⟨x₀, hx₀, hz⟩ := hs
  obtain ⟨z, hzD, rfl⟩ := mem_intrinsicInterior.mp hx₀
  let V := (affineSpan ℝ D).direction
  let L : V →ᵃ[ℝ] X := V.subtype.toAffineMap + AffineMap.const ℝ V z.val
  let C := B.comp V.subtypeL
  let H := A.comp V.subtypeL
  let P := polyhedron C (d - B z.val) H (b - A z.val)
  have hD : (0 : V) ∈ interior (L ⁻¹' D) := by
    let F : V → affineSpan ℝ D := fun w =>
      ⟨w.val + z.val, AffineSubspace.vadd_mem_of_mem_direction w.property z.property⟩
    have hF : Continuous F := (continuous_subtypeVal.add continuous_const).subtype_mk _
    apply preimage_interior_subset_interior_preimage (t := Subtype.val ⁻¹' D) hF
    rw [Set.mem_preimage, show F 0 = z by apply Subtype.ext; simp [F]]
    exact hzD
  have hP (w : V) : w ∈ P ↔ L w ∈ polyhedron B d A b := by
    change B w.val ≤ d - B z.val ∧ A w.val = b - A z.val ↔
      B (w.val + z.val) ≤ d ∧ A (w.val + z.val) = b
    rw [map_add, map_add, le_sub_iff_add_le, eq_sub_iff_add_eq]
  have h₀ : (0 : V) ∈ P := (hP 0).mpr (by simpa [L] using hz)
  obtain ⟨a, β, hβ, hl⟩ := exists_affine_support (hf.comp_affineMap L)
    (P := P) convex_polyhedron hD h₀ (p := p) (fun w hw => hp _ ⟨hw.1, (hP w).mp hw.2⟩)
  obtain ⟨μ, ν, hμ, rfl, hcost⟩ := affine_farkas ⟨_, h₀⟩ hβ
  refine ⟨μ, ν, hμ, fun x hx => ?_⟩
  let w : V := ⟨x - z.val, AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ D hx) z.property⟩
  have hw : L w = x := sub_add_cancel _ _
  have hh := hl w (show L w ∈ D by rwa [hw])
  rw [Function.comp_apply, hw, inner_add_left, C.adjoint_inner_left, H.adjoint_inner_left] at hh
  change p ≤ f x + (⟪μ, B (x - z.val)⟫ + ⟪ν, A (x - z.val)⟫) - β at hh
  simp only [map_sub, inner_sub_right] at hh hcost ⊢
  linarith

end Optimlib.Mixed
