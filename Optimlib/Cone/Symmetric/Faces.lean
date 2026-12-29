/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Jordan.Primitive
public import Optimlib.Cone.Face
public import Optimlib.Cone.Symmetric.Projection

/-!
# Faces of the cone of Jordan squares

An idempotent cuts out the squares in its Peirce one-space. A square is interior
in the algebra on its positive spectral support, so this cut gives its minimal
face. Every nonempty face has exactly one such idempotent.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib.IsJordanProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {prod : E → E → E} {e : E} (h : IsJordanProduct prod e) {x y c d : E}

include h in
private theorem prod_unit_sub (c x : E) : prod (e - c) x = x - prod c x := by
  rw [← h.leftMul_apply, map_sub, LinearMap.sub_apply, leftMul_apply, leftMul_apply, h.unit_left]

variable [FiniteDimensional ℝ E]

/-- The squares in the Peirce one-space at `c`. -/
noncomputable def peirceFace (c : E) : Set E := (h.squareCone : Set E) ∩ (h.peirce c 1 : Set E)

/-- Membership requires both positivity and weight one. -/
theorem mem_peirceFace : x ∈ h.peirceFace c ↔ x ∈ h.squareCone ∧ prod c x = x :=
  and_congr_right fun _ => h.mem_peirce_one

/-- An idempotent belongs to the face it defines. -/
theorem self_mem_peirceFace (hc : prod c c = c) : c ∈ h.peirceFace c :=
  h.mem_peirceFace.mpr ⟨h.mem_squareCone.mpr ⟨c, hc⟩, hc⟩

private theorem unit_sub_mem_squareCone (hc : prod c c = c) : e - c ∈ h.squareCone := by
  refine h.mem_squareCone.mpr ⟨e - c, ?_⟩
  rw [h.prod_unit_sub, h.comm c, h.prod_unit_sub, hc, sub_self, sub_zero]

/-- The Peirce cut equals the orthogonality cut by the complementary idempotent. -/
theorem peirceFace_eq_supportFace (hc : prod c c = c) :
    h.peirceFace c = (supportFace h.squareCone (e - c) : Set E) := by
  ext x
  rw [h.mem_peirceFace, SetLike.mem_coe, mem_supportFace]
  refine and_congr_right fun hx => ?_
  rw [h.inner_eq_zero_iff_prod_eq_zero (h.unit_sub_mem_squareCone hc) hx,
    h.prod_unit_sub, sub_eq_zero, eq_comm]

/-- With the positive dual convention the exposing functional is the *negative* pairing. -/
theorem peirceFace_eq_toExposed (hc : prod c c = c) :
    h.peirceFace c = (-innerSL ℝ (e - c)).toExposed (h.squareCone : Set E) := by
  rw [h.peirceFace_eq_supportFace hc]
  ext x
  change x ∈ supportFace h.squareCone (e - c) ↔
    x ∈ h.squareCone ∧ ∀ z ∈ h.squareCone, -⟪e - c, z⟫ ≤ -⟪e - c, x⟫
  rw [mem_supportFace]
  have hn {z : E} (hz : z ∈ h.squareCone) :=
    h.inner_nonneg_of_mem_squareCone (h.unit_sub_mem_squareCone hc) hz
  refine and_congr_right fun hx => ⟨fun he z hz => ?_, fun hm => ?_⟩
  · rw [he, neg_le_neg_iff]
    exact hn hz
  · exact le_antisymm (by simpa using hm 0 h.squareCone.zero_mem) (hn hx)

/-- Every idempotent defines an exposed set. -/
theorem peirceFace_isExposed (hc : prod c c = c) :
    IsExposed ℝ (h.squareCone : Set E) (h.peirceFace c) := by
  rw [h.peirceFace_eq_toExposed hc]
  exact ContinuousLinearMap.toExposed.isExposed

/-- The idempotent cut is a face in the general cone API. -/
theorem peirceFace_isConeFace (hc : prod c c = c) : IsConeFace h.squareCone (h.peirceFace c) := by
  rw [h.peirceFace_eq_supportFace hc]
  apply supportFace_isConeFace
  rw [h.innerDual_squareCone]
  exact h.unit_sub_mem_squareCone hc

/-- Zero cuts out the vertex. -/
theorem peirceFace_zero : h.peirceFace 0 = {0} := by
  ext x
  rw [h.mem_peirceFace, h.zero_left, Set.mem_singleton_iff]
  exact ⟨fun hx => hx.2.symm, by rintro rfl; exact ⟨h.squareCone.zero_mem, rfl⟩⟩

/-- The unit cuts out the whole cone. -/
theorem peirceFace_unit : h.peirceFace e = (h.squareCone : Set E) := by
  ext x
  simp [h.mem_peirceFace, h.unit_left]

/-- If two idempotents define the same face, each acts as the unit on the other. -/
theorem peirceFace_inj (hc : prod c c = c) (hd : prod d d = d) :
    h.peirceFace c = h.peirceFace d ↔ c = d := by
  refine ⟨fun he => ?_, congrArg h.peirceFace⟩
  have hdc : c ∈ h.peirceFace d := he ▸ h.self_mem_peirceFace hc
  have hcd : d ∈ h.peirceFace c := he.symm ▸ h.self_mem_peirceFace hd
  rw [← (h.mem_peirceFace.mp hdc).2, h.comm, (h.mem_peirceFace.mp hcd).2]

/-- The face is exactly the inclusion of the square cone of the Peirce subalgebra. -/
theorem peirceFace_eq_image_squareCone (hc : prod c c = c) :
    h.peirceFace c = (h.peirce c 1).subtypeL ''
      ((h.peirceJordan hc).squareCone : Set (h.peirce c 1)) := by
  ext x
  constructor
  · intro hx
    refine ⟨⟨x, hx.2⟩, (h.peirceJordan hc).mem_squareCone_iff_inner_nonneg.mpr ?_, rfl⟩
    exact fun u => h.mem_squareCone_iff_inner_nonneg.mp hx.1 u
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨v, rfl⟩ := (h.peirceJordan hc).mem_squareCone.mp hu
    exact ⟨h.square_mem_squareCone v, (h.peirceProd hc v v).property⟩

local notation "σ" => (fun t : ℝ => ite (0 < t) (1 : ℝ) 0)

/-- In the Peirce algebra on its positive support, a square has strictly positive spectrum. -/
theorem mem_interior_peirce_squareCone (hx : x ∈ h.squareCone) :
    (⟨x, h.mem_peirce_one.mpr (h.prod_spectralMap_pos_eq_self hx)⟩ :
      h.peirce (h.spectralMap σ x) 1) ∈
        interior ((h.peirceJordan (h.idempotent_spectralMap_pos x)).squareCone :
          Set (h.peirce (h.spectralMap σ x) 1)) := by
  let J := h.peirceJordan (h.idempotent_spectralMap_pos x)
  let X : h.peirce (h.spectralMap σ x) 1 :=
    ⟨x, h.mem_peirce_one.mpr (h.prod_spectralMap_pos_eq_self hx)⟩
  obtain ⟨n, u, a, hu, he⟩ := J.exists_spectralIdempotents X
  refine (J.mem_interior_squareCone_iff_pos hu he).mpr fun i => ?_
  have hp : 0 < ⟪X, h.peirceProd (h.idempotent_spectralMap_pos x) (u i) (u i)⟫ := by
    refine lt_of_le_of_ne (h.mem_squareCone_iff_inner_nonneg.mp hx (u i)) fun hz => ?_
    have hzero := h.mem_peirce_zero_spectralMap_pos hx hz.symm
    exact hu.ne_zero i (Subtype.ext ((h.mem_peirce_one.mp (u i).property).symm.trans
      (h.mem_peirce_zero.mp hzero)))
  rwa [← J.inner, J.comm X, he, hu.prod_sum, real_inner_smul_left,
    mul_pos_iff_of_pos_right (real_inner_self_pos.mpr (hu.ne_zero i))] at hp

/-- Every square lies in the relative interior of its support face. -/
theorem mem_intrinsicInterior_peirceFace (hx : x ∈ h.squareCone) :
    x ∈ intrinsicInterior ℝ (h.peirceFace (h.spectralMap σ x)) := by
  have hi := h.idempotent_spectralMap_pos x
  rw [h.peirceFace_eq_image_squareCone hi,
    intrinsicInterior_image_linear _ (h.peirceJordan hi).convex_squareCone]
  exact ⟨_, interior_subset_intrinsicInterior (h.mem_interior_peirce_squareCone hx), rfl⟩

/-- Within its support face a positive multiple of `x` dominates each `y`. -/
theorem exists_smul_sub_mem_squareCone_of_mem_peirceFace (hx : x ∈ h.squareCone)
    (hy : y ∈ h.peirceFace (h.spectralMap σ x)) :
    ∃ t : ℝ, 1 < t ∧ t • x - y ∈ h.squareCone := by
  obtain ⟨z, hz, a, b, ha, hb, hab, he⟩ :=
    exists_openSegment_of_mem_intrinsicInterior (h.mem_intrinsicInterior_peirceFace hx) hy
  refine ⟨a⁻¹, (one_lt_inv₀ ha).mpr ((lt_add_of_pos_right a hb).trans_eq hab), ?_⟩
  rw [← he, smul_add, inv_smul_smul₀ ha.ne', add_sub_cancel_left]
  exact h.squareCone.smul_mem (h.squareCone.smul_mem hz.1 hb.le) (inv_nonneg.mpr ha.le)

/-- The minimal face at a square is determined by its positive spectral support. -/
theorem minimalFace_squareCone_singleton (hx : x ∈ h.squareCone) :
    minimalFace h.squareCone {x} = h.peirceFace (h.spectralMap σ x) :=
  ((h.peirceFace_isConeFace (h.idempotent_spectralMap_pos x)).eq_minimalFace_singleton
    (h.mem_intrinsicInterior_peirceFace hx)).symm

/-- Every nonempty face comes from a unique idempotent. No closedness of `F` is assumed. -/
theorem existsUnique_peirceFace {F : Set E} (hF : IsConeFace h.squareCone F) (hne : F.Nonempty) :
    ∃! c, prod c c = c ∧ F = h.peirceFace c := by
  obtain ⟨x, hx⟩ := Set.Nonempty.intrinsicInterior hF.1 hne
  have he := (hF.eq_minimalFace_singleton hx).trans
    (h.minimalFace_squareCone_singleton (hF.2.subset (intrinsicInterior_subset hx)))
  have hc := h.idempotent_spectralMap_pos x
  exact ⟨_, ⟨hc, he⟩, fun d hd => (h.peirceFace_inj hd.1 hc).mp (hd.2.symm.trans he)⟩

end Optimlib.IsJordanProduct
