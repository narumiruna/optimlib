/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-! # Zero and one cut on a ray, a cone containing a line, and invalid certificates -/

set_option autoImplicit false

open Set
open scoped RealInnerProductSpace

namespace Optimlib.Examples.FacialReduction

local notation "K" => ProperCone.nonneg ℝ ℝ
local notation "A" => ContinuousLinearMap.id ℝ ℝ
local notation "Z" => (⊥ : ProperCone ℝ ℝ)

/-- Neither taking the minimal face of the whole ray nor a zero normal shrinks it. -/
theorem whole_ray : minimalFace K (K : Set ℝ) = (K : Set ℝ) ∧ supportFace K 0 = K :=
  ⟨Subset.antisymm ((IsConeFace.refl K).minimalFace_subset Subset.rfl)
    (subset_minimalFace K _), supportFace_zero K⟩

/-- The equation `x = 1` requires no cuts, and no legal first step exists. -/
theorem at_one : FacialChain A 1 K [] K ∧ RelativeSlater K A 1 ∧
    (¬ ∃ y, FacialCertificate K A 1 y) ∧ minimalFace K {1} = (K : Set ℝ) := by
  have hi : (1 : ℝ) ∈ intrinsicInterior ℝ (K : Set ℝ) := by
    apply interior_subset_intrinsicInterior
    change (1 : ℝ) ∈ interior (Ici 0)
    simp
  have hs : RelativeSlater K A 1 := relativeSlater_iff.mpr ⟨1, hi, rfl⟩
  exact ⟨.nil K, hs, fun ⟨_, h⟩ => h.not_relativeSlater hs,
    ((IsConeFace.refl K).eq_minimalFace_singleton hi).symm⟩

/-- A singleton has empty interior on the line but fills its own zero-dimensional span. -/
theorem zero_face : Module.finrank ℝ (coneSpan Z) = 0 ∧ interior (Z : Set ℝ) = ∅ ∧
    (coneSpan Z).subtypeL '' interior (spanCone Z : Set (coneSpan Z)) = {0} ∧
    RelativeSlater Z A 0 := by
  have hi : intrinsicInterior ℝ (Z : Set ℝ) = {0} := by
    rw [ProperCone.coe_bot, intrinsicInterior_singleton]
  refine ⟨?_, ?_, (image_interior_spanCone Z).trans hi,
    relativeSlater_iff.mpr ⟨0, by rw [hi]; exact mem_singleton_self _, rfl⟩⟩
  · rw [coneSpan, ProperCone.coe_bot, Submodule.span_singleton_eq_bot.mpr rfl, finrank_bot]
  · rw [ProperCone.coe_bot, interior_singleton]

/-- For `x = 0`, the multiplier `1` gives the proper cut with positive witness `1`. -/
theorem zero_certificate : FacialCertificate K A 0 1 ∧ supportFace K ((A).adjoint 1) = Z := by
  constructor
  · refine ⟨ProperCone.mem_innerDual.mpr ?_, inner_zero_left _, 1,
      ProperCone.mem_nonneg.mpr zero_le_one, ?_⟩
    · intro x hx
      simpa [Real.inner_apply] using (show 0 ≤ x from hx)
    · simp
  · ext x
    simp [mem_supportFace, ProperCone.mem_nonneg]
    rintro rfl
    exact le_rfl

/-- The one-step sequence reaches the minimal face and stops. -/
theorem at_zero : FacialChain A 0 K [1] Z ∧ ¬ RelativeSlater K A 0 ∧
    (¬ ∃ y, FacialCertificate Z A 0 y) ∧ minimalFace K (conicFeasible K A 0) = {0} := by
  have hc : FacialChain A 0 K [1] Z :=
    .cons zero_certificate.1 (by rw [zero_certificate.2]; exact .nil _)
  have hf : (conicFeasible K A 0).Nonempty := ⟨0, rfl, (K).zero_mem⟩
  have hs := zero_face.2.2.2
  exact ⟨hc, zero_certificate.1.not_relativeSlater, (hc.terminal_iff hf).mpr hs,
    (hc.eq_minimalFace hs).symm⟩

/-- A different choice of multipliers still takes exactly one step to the same zero face. -/
theorem terminal_ray {ys : List ℝ} {F : ProperCone ℝ ℝ} (hc : FacialChain A 0 K ys F)
    (ht : ¬ ∃ y, FacialCertificate F A 0 y) : F = Z ∧ ys.length = 1 := by
  have hf : (conicFeasible K A 0).Nonempty := ⟨0, rfl, (K).zero_mem⟩
  refine ⟨hc.eq_of_terminal at_zero.1 hf ht at_zero.2.2.1, le_antisymm ?_ ?_⟩
  · exact hc.length_le.trans ((coneSpan K).finrank_le.trans_eq (Module.finrank_self ℝ))
  · apply List.length_pos_iff.mpr
    rintro rfl
    cases hc
    exact ht ⟨1, zero_certificate.1⟩

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- With a half-plane as cone, the minimal face of the origin is the entire boundary line. -/
theorem half_plane :
    let w : Plane := !₂[1, 0]
    let H := (K).comap (innerSL ℝ w)
    let I := ContinuousLinearMap.id ℝ Plane
    ∃ ys F, FacialChain I 0 H ys F ∧ RelativeSlater F I 0 ∧ (F : Set Plane) = {x | x 0 = 0} := by
  intro w H I
  have hw : w ∈ ProperCone.innerDual (H : Set Plane) := by
    refine ProperCone.mem_innerDual.mpr fun x hx => ?_
    rw [real_inner_comm]
    exact hx
  have h0 : (0 : Plane) ∈ conicFeasible H I 0 := ⟨rfl, H.zero_mem⟩
  obtain ⟨ys, F, hc, hs⟩ := exists_facialChain (show (conicFeasible H I 0).Nonempty from ⟨0, h0⟩)
  refine ⟨ys, F, hc, hs, ?_⟩
  rw [hc.eq_minimalFace hs]
  have hsub : conicFeasible H I 0 ⊆ (supportFace H w : Set Plane) := by
    intro x hx
    exact mem_supportFace.mpr ⟨hx.2, by rw [show x = 0 from hx.1, inner_zero_right]⟩
  have hwx (x : Plane) : ⟪w, x⟫ = x 0 := by
    simp [w, PiLp.inner_apply, Fin.sum_univ_two]
  ext x
  constructor
  · intro hx
    have he := (supportFace_isConeFace hw).minimalFace_subset hsub hx
    exact (hwx x).symm.trans (mem_supportFace.mp he).2
  · intro hx
    have he : ⟪w, x⟫ = 0 := (hwx x).trans hx
    have hp : x ∈ H := he.ge
    have hn : -x ∈ H := show 0 ≤ ⟪w, -x⟫ by rw [inner_neg_right, he, neg_zero]
    have hm : IsConeFace H (minimalFace H (conicFeasible H I 0)) :=
      minimalFace_isConeFace (fun _ hz => hz.2)
    exact hm.2.left_mem_of_mem_openSegment hp hn (subset_minimalFace H _ h0)
      (by simpa only [midpoint_self_neg] using midpoint_mem_openSegment (𝕜 := ℝ) x (-x))

/-- For repeated equations `x = 0, x = 0`, the nonzero multiplier `(1,-1)`
passes both weak checks but cannot cut. The multiplier `(1,0)` can. -/
theorem redundant_multiplier :
    let e : Plane := !₂[1, 1]
    let B := (innerSL ℝ e).adjoint
    let y : Plane := !₂[1, -1]
    (∀ x, B x = !₂[x, x]) ∧ y ≠ 0 ∧ B.adjoint y = 0 ∧
      B.adjoint y ∈ ProperCone.innerDual (K : Set ℝ) ∧ ⟪(0 : Plane), y⟫ = 0 ∧
      ¬ FacialCertificate K B 0 y ∧ FacialCertificate K B 0 !₂[1, 0] := by
  intro e B y
  have hy : B.adjoint y = 0 := by
    unfold B
    rw [ContinuousLinearMap.adjoint_adjoint]
    norm_num [e, y, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
  refine ⟨?_, ?_, hy, ?_, inner_zero_left _, ?_, ?_⟩
  · intro x
    unfold B
    rw [ContinuousLinearMap.adjoint_innerSL_apply, ContinuousLinearMap.toSpanSingleton_apply]
    ext i
    fin_cases i <;> simp [e]
  · intro h
    have := congrArg (fun z : Plane => z 0) h
    norm_num [y] at this
  · rw [hy]
    exact (ProperCone.innerDual (K : Set ℝ)).zero_mem
  · rintro ⟨-, -, z, -, hz⟩
    rw [hy, inner_zero_left] at hz
    exact lt_irrefl _ hz
  · have he : B.adjoint !₂[1, 0] = 1 := by
      unfold B
      rw [ContinuousLinearMap.adjoint_adjoint]
      norm_num [e, PiLp.inner_apply, Real.inner_apply, Fin.sum_univ_two]
    rw [FacialCertificate, he, inner_zero_left]
    simpa only [FacialCertificate, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      inner_zero_left] using zero_certificate.1

/-- If `0x = 1`, neither a relative Slater point nor a reduction certificate exists.
The nonempty-slice hypothesis in the alternative is necessary. -/
theorem infeasible_no_certificate :
    let B : ℝ →L[ℝ] ℝ := 0
    conicFeasible K B 1 = ∅ ∧ ¬ RelativeSlater K B 1 ∧ ¬ ∃ y, FacialCertificate K B 1 y := by
  intro B
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp [conicFeasible, B]
  · simp [relativeSlater_iff, B]
  · rintro ⟨y, -, -, z, -, hz⟩
    rw [ContinuousLinearMap.adjoint_inner_left] at hz
    simp [B] at hz

end Optimlib.Examples.FacialReduction

#print axioms Optimlib.IsConeFace
#print axioms Optimlib.IsConeFace.refl
#print axioms Optimlib.IsConeFace.trans
#print axioms Optimlib.minimalFace
#print axioms Optimlib.subset_minimalFace
#print axioms Optimlib.minimalFace_isConeFace
#print axioms Optimlib.IsConeFace.minimalFace_subset
#print axioms Optimlib.IsConeFace.eq_minimalFace
#print axioms Optimlib.IsConeFace.eq_minimalFace_singleton
#print axioms Optimlib.supportFace
#print axioms Optimlib.mem_supportFace
#print axioms Optimlib.supportFace_zero
#print axioms Optimlib.supportFace_isExposed
#print axioms Optimlib.supportFace_isConeFace
#print axioms Optimlib.coneSpan
#print axioms Optimlib.spanCone
#print axioms Optimlib.image_spanCone
#print axioms Optimlib.image_interior_spanCone
#print axioms Optimlib.interior_spanCone_nonempty
#print axioms Optimlib.RelativeSlater
#print axioms Optimlib.relativeSlater_iff
#print axioms Optimlib.FacialCertificate
#print axioms Optimlib.FacialCertificate.conicFeasible_eq
#print axioms Optimlib.FacialCertificate.span_lt
#print axioms Optimlib.FacialCertificate.not_relativeSlater
#print axioms Optimlib.exists_certificate_iff_not_relativeSlater
#print axioms Optimlib.FacialChain
#print axioms Optimlib.FacialChain.nil
#print axioms Optimlib.FacialChain.cons
#print axioms Optimlib.FacialChain.conicFeasible_eq
#print axioms Optimlib.FacialChain.isConeFace
#print axioms Optimlib.FacialChain.length_le
#print axioms Optimlib.exists_facialChain
#print axioms Optimlib.FacialChain.eq_minimalFace
#print axioms Optimlib.FacialChain.terminal_iff
#print axioms Optimlib.FacialChain.eq_of_terminal
#print axioms Optimlib.Examples.FacialReduction.whole_ray
#print axioms Optimlib.Examples.FacialReduction.at_one
#print axioms Optimlib.Examples.FacialReduction.zero_face
#print axioms Optimlib.Examples.FacialReduction.zero_certificate
#print axioms Optimlib.Examples.FacialReduction.at_zero
#print axioms Optimlib.Examples.FacialReduction.terminal_ray
#print axioms Optimlib.Examples.FacialReduction.half_plane
#print axioms Optimlib.Examples.FacialReduction.redundant_multiplier
#print axioms Optimlib.Examples.FacialReduction.infeasible_no_certificate
