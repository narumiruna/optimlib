/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Face
public import Optimlib.Problem.ConicProgram
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Finite facial reduction for a conic slice

On a nonempty slice a reduction certificate exists exactly when strict feasibility
fails in the span of the current face. Every cut preserves the slice and lowers
the dimension of the span. All terminal chains therefore reach the minimal face.
-/

@[expose] public section

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  {K F G : ProperCone ℝ X} {A : X →L[ℝ] Y} {b y : Y} {ys zs : List Y}

/-- Strict feasibility after changing the variable space to the span of `F`. -/
def RelativeSlater (F : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) : Prop :=
  ∃ u ∈ interior (spanCone F : Set (coneSpan F)), (A.comp (coneSpan F).subtypeL) u = b

/-- Relative strict feasibility means that the slice meets the intrinsic interior. -/
theorem relativeSlater_iff :
    RelativeSlater F A b ↔ ∃ x ∈ intrinsicInterior ℝ (F : Set X), A x = b := by
  rw [← image_interior_spanCone]
  constructor
  · rintro ⟨u, hu, he⟩
    exact ⟨_, ⟨u, hu, rfl⟩, he⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, he⟩
    exact ⟨u, hu, he⟩

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

/-- A multiplier that vanishes on the slice and exposes a *proper* cut of `F`.
The last condition excludes all normals that vanish on the entire cone. -/
def FacialCertificate (F : ProperCone ℝ X) (A : X →L[ℝ] Y) (b y : Y) : Prop :=
  A.adjoint y ∈ ProperCone.innerDual (F : Set X) ∧ ⟪b, y⟫ = 0 ∧
    ∃ z ∈ F, 0 < ⟪A.adjoint y, z⟫

/-- Cutting with a certificate preserves every feasible point. -/
theorem FacialCertificate.conicFeasible_eq (h : FacialCertificate F A b y) :
    conicFeasible (supportFace F (A.adjoint y)) A b = conicFeasible F A b := by
  ext x
  constructor
  · exact fun hx => ⟨hx.1, (mem_supportFace.mp hx.2).1⟩
  · intro hx
    refine ⟨hx.1, mem_supportFace.mpr ⟨hx.2, ?_⟩⟩
    rw [ContinuousLinearMap.adjoint_inner_left, hx.1, real_inner_comm, h.2.1]

/-- The new span lies in the kernel of the pairing; a positive witness lies outside it. -/
theorem FacialCertificate.span_lt (h : FacialCertificate F A b y) :
    coneSpan (supportFace F (A.adjoint y)) < coneSpan F := by
  have hk : coneSpan (supportFace F (A.adjoint y)) ≤
      (innerSL ℝ (A.adjoint y)).toLinearMap.ker :=
    Submodule.span_le.mpr fun _ hx => (mem_supportFace.mp hx).2
  refine lt_of_le_not_ge (Submodule.span_mono fun _ hx => (mem_supportFace.mp hx).1) ?_
  intro hle
  obtain ⟨z, hz, hpos⟩ := h.2.2
  exact hpos.ne' (hk (hle (Submodule.subset_span hz)))

/-- A feasible intrinsic interior point precludes a proper cut: extend the
segment from a positive witness past the proposed point. -/
theorem FacialCertificate.not_relativeSlater (h : FacialCertificate F A b y) :
    ¬ RelativeSlater F A b := by
  intro hs
  obtain ⟨x, hi, he⟩ := relativeSlater_iff.mp hs
  have hx : x ∈ conicFeasible (supportFace F (A.adjoint y)) A b := by
    rw [h.conicFeasible_eq]
    exact ⟨he, intrinsicInterior_subset hi⟩
  obtain ⟨z, hz, hpos⟩ := h.2.2
  obtain ⟨v, hv, hseg⟩ := exists_openSegment_of_mem_intrinsicInterior hi hz
  have hz' := (supportFace_isExposed h.1).isExtreme.left_mem_of_mem_openSegment hz hv hx.2 hseg
  exact hpos.ne' (mem_supportFace.mp hz').2

/-- Separation in a space where the cone has nonempty ordinary interior. -/
private theorem exists_certificate_of_disjoint_interior (hf : (conicFeasible F A b).Nonempty)
    (hi : (interior (F : Set X)).Nonempty)
    (hd : Disjoint (interior (F : Set X)) {x | A x = b}) :
    ∃ y, FacialCertificate F A b y := by
  obtain ⟨x₀, he, hx₀⟩ := hf
  have hc : Convex ℝ {x | A x = b} := (convex_singleton b).linear_preimage A.toLinearMap
  obtain ⟨f, a, hstrict, hbound⟩ := geometric_hahn_banach_open F.convex.interior isOpen_interior hc hd
  have hle : closure (interior (F : Set X)) ⊆ {x | f x ≤ a} :=
    closure_minimal (fun x hx => (hstrict x hx).le) (isClosed_le f.continuous continuous_const)
  rw [F.convex.closure_interior_eq_closure_of_nonempty_interior hi, F.isClosed.closure_eq] at hle
  -- Equality at the feasible point and the two cone points 0 and 2x₀ pin down the level.
  have hval : f x₀ = a := le_antisymm (hle hx₀) (hbound x₀ he)
  have ha : a = 0 := by
    have hlo : f 0 ≤ a := hle F.zero_mem
    have hhi : f (x₀ + x₀) ≤ a := hle (F.add_mem hx₀ hx₀)
    rw [map_zero] at hlo
    rw [map_add, hval] at hhi
    linarith
  rw [ha] at hstrict hbound hle hval
  -- Reverse the separator so the interior lies on the positive side.
  obtain ⟨v, hv⟩ := (InnerProductSpace.toDual ℝ X).surjective (-f)
  have hrep (x : X) : ⟪v, x⟫ = -f x := by
    rw [← InnerProductSpace.toDual_apply_apply, hv]
    rfl
  have hker : v ∈ A.toLinearMap.kerᗮ := by
    rw [Submodule.mem_orthogonal']
    intro d hd
    change A d = 0 at hd
    change ∀ x, A x = b → 0 ≤ f x at hbound
    have hp := hbound (x₀ + d) (by simp [he, hd])
    have hm := hbound (x₀ - d) (by simp [he, hd])
    rw [map_add, hval] at hp
    rw [map_sub, hval] at hm
    rw [hrep]
    linarith
  rw [A.orthogonal_ker,
    A.adjoint.toLinearMap.range.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq] at hker
  obtain ⟨y, hy⟩ := hker
  change A.adjoint y = v at hy
  refine ⟨y, ProperCone.mem_innerDual.mpr ?_, ?_, ?_⟩
  · intro z hz
    rw [real_inner_comm, hy, hrep, neg_nonneg]
    exact hle hz
  · rw [real_inner_comm, ← he, ← ContinuousLinearMap.adjoint_inner_left, hy, hrep, hval, neg_zero]
  · obtain ⟨z, hz⟩ := hi
    refine ⟨z, interior_subset hz, ?_⟩
    rw [hy, hrep, neg_pos]
    exact hstrict z hz

/-- Facial reduction alternative for a nonempty slice. No rank or ambient
interior hypothesis is needed: separate in the span, then lift the certificate. -/
theorem exists_certificate_iff_not_relativeSlater (hf : (conicFeasible F A b).Nonempty) :
    (∃ y, FacialCertificate F A b y) ↔ ¬ RelativeSlater F A b := by
  refine ⟨fun ⟨_, h⟩ => h.not_relativeSlater, fun hn => ?_⟩
  let B := A.comp (coneSpan F).subtypeL
  have hf' : (conicFeasible (spanCone F) B b).Nonempty := by
    obtain ⟨x, he, hx⟩ := hf
    exact ⟨⟨x, Submodule.subset_span hx⟩, he, hx⟩
  obtain ⟨y, h⟩ := exists_certificate_of_disjoint_interior hf' (interior_spanCone_nonempty F)
    (disjoint_left.mpr fun u hu he => hn ⟨u, hu, he⟩)
  refine ⟨y, ProperCone.mem_innerDual.mpr ?_, h.2.1, ?_⟩
  · intro x hx
    let u : coneSpan F := ⟨x, Submodule.subset_span hx⟩
    have hu : u ∈ spanCone F := hx
    have hp := ProperCone.mem_innerDual.mp h.1 hu
    rw [ContinuousLinearMap.adjoint_inner_right] at hp ⊢
    exact hp
  · obtain ⟨u, hu, hp⟩ := h.2.2
    refine ⟨(coneSpan F).subtypeL u, hu, ?_⟩
    rw [ContinuousLinearMap.adjoint_inner_left] at hp ⊢
    exact hp

/-- A sequence of certified reductions, indexed by its initial cone, its list of
multipliers in chronological order, and its final cone. Its length is `ys.length`. -/
inductive FacialChain (A : X →L[ℝ] Y) (b : Y) : ProperCone ℝ X → List Y → ProperCone ℝ X → Prop
  | nil (K : ProperCone ℝ X) : FacialChain A b K [] K
  | cons {K F : ProperCone ℝ X} {y : Y} {ys : List Y} (hy : FacialCertificate K A b y)
      (hs : FacialChain A b (supportFace K (A.adjoint y)) ys F) : FacialChain A b K (y :: ys) F

/-- Any chain, terminal or not, preserves the whole slice. -/
theorem FacialChain.conicFeasible_eq (h : FacialChain A b K ys F) :
    conicFeasible F A b = conicFeasible K A b := by
  induction h with
  | nil => rfl
  | cons hy _ ih => exact ih.trans hy.conicFeasible_eq

/-- Each endpoint is a face of the original cone. -/
theorem FacialChain.isConeFace (h : FacialChain A b K ys F) : IsConeFace K (F : Set X) := by
  induction h with
  | nil => exact IsConeFace.refl _
  | cons hy _ ih => exact (supportFace_isConeFace hy.1).trans ih

/-- Every legal chain has length at most the initial span dimension. -/
theorem FacialChain.length_le (h : FacialChain A b K ys F) :
    ys.length ≤ Module.finrank ℝ (coneSpan K) := by
  induction h with
  | nil => exact Nat.zero_le _
  | cons hy _ ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (Submodule.finrank_lt_finrank_of_lt hy.span_lt))

/-- A nonempty slice has a finite chain ending at a relatively strictly feasible face. -/
theorem exists_facialChain (hf : (conicFeasible K A b).Nonempty) :
    ∃ (ys : List Y) (F : ProperCone ℝ X), FacialChain A b K ys F ∧ RelativeSlater F A b := by
  generalize he : Module.finrank ℝ (coneSpan K) = n
  induction n using Nat.strong_induction_on generalizing K with
  | ind n ih =>
    by_cases hs : RelativeSlater K A b
    · exact ⟨[], K, .nil K, hs⟩
    obtain ⟨y, hy⟩ := (exists_certificate_iff_not_relativeSlater hf).mpr hs
    have hlt := Submodule.finrank_lt_finrank_of_lt hy.span_lt
    rw [he] at hlt
    obtain ⟨ys, F, hc, hF⟩ := ih _ hlt (K := supportFace K (A.adjoint y))
      (by rwa [hy.conicFeasible_eq]) rfl
    exact ⟨y :: ys, F, .cons hy hc, hF⟩

/-- Relative strict feasibility at the endpoint identifies the original slice's minimal face. -/
theorem FacialChain.eq_minimalFace (h : FacialChain A b K ys F) (hs : RelativeSlater F A b) :
    (F : Set X) = minimalFace K (conicFeasible K A b) := by
  rw [← h.conicFeasible_eq]
  obtain ⟨x, hi, he⟩ := relativeSlater_iff.mp hs
  exact h.isConeFace.eq_minimalFace (fun _ hz => hz.2) ⟨he, intrinsicInterior_subset hi⟩ hi

/-- With a feasible starting slice, a chain cannot be extended exactly when its
endpoint has a Slater point in its span. -/
theorem FacialChain.terminal_iff (h : FacialChain A b K ys F)
    (hf : (conicFeasible K A b).Nonempty) :
    (¬ ∃ y, FacialCertificate F A b y) ↔ RelativeSlater F A b := by
  rw [← h.conicFeasible_eq] at hf
  rw [exists_certificate_iff_not_relativeSlater hf, not_not]

/-- Different choices of multipliers cannot change the terminal face. -/
theorem FacialChain.eq_of_terminal (h : FacialChain A b K ys F) (h' : FacialChain A b K zs G)
    (hf : (conicFeasible K A b).Nonempty) (ht : ¬ ∃ y, FacialCertificate F A b y)
    (ht' : ¬ ∃ y, FacialCertificate G A b y) : F = G :=
  SetLike.coe_injective ((h.eq_minimalFace ((h.terminal_iff hf).mp ht)).trans
    (h'.eq_minimalFace ((h'.terminal_iff hf).mp ht')).symm)

end Optimlib
