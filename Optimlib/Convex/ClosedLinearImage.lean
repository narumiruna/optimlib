/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.Recession

/-!
# Closed linear images of convex sets

When the kernel recession directions are reversible, a complementary subspace
preserves the image and removes all nonzero kernel recession directions. On
this slice, bounded closed convex regions in the image have compact lifts.
-/

@[expose] public section

set_option autoImplicit false

open Filter Set
open scoped Topology

namespace Optimlib

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set E}

/-- A linear map sends any recession direction to a recession direction of the image. -/
theorem image_recessionCone_subset (L : E →L[ℝ] F) (C : Set E) :
    L '' recessionCone C ⊆ recessionCone (L '' C) := by
  rintro _ ⟨d, hd, rfl⟩ _ ⟨x, hx, rfl⟩ t ht
  exact ⟨_, hd x hx t ht, by rw [map_add, map_smul]⟩

variable [FiniteDimensional ℝ E]

/-- Translate each point along the reversible kernel directions to a linear complement. -/
private theorem exists_recessionCone_slice (L : E →L[ℝ] F)
    (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (hker : ∀ d ∈ recessionCone C, L d = 0 → -d ∈ recessionCone C) :
    ∃ D ⊆ C, D.Nonempty ∧ IsClosed D ∧ Convex ℝ D ∧ L '' C = L '' D ∧
      ∀ d ∈ recessionCone D, L d = 0 → d = 0 := by
  let N : Submodule ℝ E :=
    { carrier := {d | d ∈ recessionCone C ∧ L d = 0}
      zero_mem' := ⟨zero_mem_recessionCone C, map_zero L⟩
      add_mem' := by
        intro d e hd he
        exact ⟨add_mem_recessionCone hd.1 he.1, by rw [map_add, hd.2, he.2, zero_add]⟩
      smul_mem' := by
        intro a d hd
        refine ⟨?_, by rw [map_smul, hd.2, smul_zero]⟩
        rcases le_total 0 a with ha | ha
        · exact smul_mem_recessionCone ha hd.1
        · simpa only [neg_smul_neg] using
            smul_mem_recessionCone (neg_nonneg.mpr ha) (hker d hd.1 hd.2) }
  obtain ⟨M, hM⟩ := N.exists_isCompl
  let D := C ∩ (M : Set E)
  have himg : L '' C = L '' D := by
    refine Subset.antisymm ?_ (image_mono inter_subset_left)
    rintro _ ⟨x, hx, rfl⟩
    have hsum : x ∈ N ⊔ M := by rw [hM.sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hsum
    have hshift := hker u hu.1 hu.2 _ hx 1 zero_le_one
    refine ⟨y, ⟨?_, hy⟩, ?_⟩
    · simpa only [one_smul, add_comm u y, add_assoc, add_neg_cancel, add_zero] using hshift
    · rw [map_add, hu.2, zero_add]
  have hD : D.Nonempty := image_nonempty.mp (himg ▸ hne.image L)
  refine ⟨D, inter_subset_left, hD, hc.inter M.isClosed_of_finiteDimensional,
    hv.inter M.convex, himg, ?_⟩
  intro d hd hLd
  have hdC := recessionCone_mono hD inter_subset_left hc hv hd
  apply Submodule.disjoint_def.mp hM.disjoint d ⟨hdC, hLd⟩
  obtain ⟨x, hx⟩ := hD
  simpa using M.sub_mem (hd x hx 1 zero_le_one).2 hx.2

/-- An unbounded lift of a bounded region would give a nonzero kernel direction. -/
private theorem isCompact_lift (L : E →L[ℝ] F) (hc : IsClosed C) (hv : Convex ℝ C)
    (hker : ∀ d ∈ recessionCone C, L d = 0 → d = 0) {B : Set F}
    (hb : IsClosed B) (hvb : Convex ℝ B) (hbb : Bornology.IsBounded B) :
    IsCompact (C ∩ L ⁻¹' B) := by
  rcases (C ∩ L ⁻¹' B).eq_empty_or_nonempty with he | hne
  · rw [he]; exact isCompact_empty
  have hcl := hc.inter (hb.preimage L.continuous)
  have hcv := hv.inter (hvb.linear_preimage L.toLinearMap)
  apply Metric.isCompact_of_isClosed_isBounded hcl
  rw [isBounded_iff_recessionCone_eq_singleton hne hcl hcv]
  refine eq_singleton_iff_unique_mem.mpr ⟨zero_mem_recessionCone _, ?_⟩
  intro d hd
  apply hker d (recessionCone_mono hne inter_subset_left hc hv hd)
  obtain ⟨x, hx⟩ := hne
  have hxB : L x ∈ B := hx.2
  have hdB : L d ∈ recessionCone B := by
    apply (mem_recessionCone_iff_of_mem hb hvb hxB).mpr
    intro t ht
    rw [← map_smul, ← map_add]
    exact (hd x hx t ht).2
  rwa [recessionCone_eq_singleton_of_isBounded ⟨_, hxB⟩ hbb, mem_singleton_iff] at hdB

/-- A closed convex set has closed linear image if its recession directions in
the kernel of the map are closed under negation. -/
theorem isClosed_linear_image_of_recessionCone (L : E →L[ℝ] F)
    (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (hker : ∀ d ∈ recessionCone C, L d = 0 → -d ∈ recessionCone C) : IsClosed (L '' C) := by
  obtain ⟨D, _, _, hDc, hDv, himg, hzero⟩ := exists_recessionCone_slice L hne hc hv hker
  rw [himg]
  apply IsSeqClosed.isClosed
  intro u y hu hy
  have hk := isCompact_lift L hDc hDv hzero Metric.isClosed_closedBall
    (convex_closedBall y 1) Metric.isBounded_closedBall
  have hlocal := (hk.image L.continuous).isClosed
  rw [image_inter_preimage] at hlocal
  exact (hlocal.mem_of_tendsto hy ((Eventually.of_forall hu).and
    (hy.eventually_mem (Metric.closedBall_mem_nhds y zero_lt_one)))).1

/-- Under the same kernel condition, every recession direction of the image lifts
to a recession direction of the original closed convex set. -/
theorem recessionCone_linear_image (L : E →L[ℝ] F)
    (hne : C.Nonempty) (hc : IsClosed C) (hv : Convex ℝ C)
    (hker : ∀ d ∈ recessionCone C, L d = 0 → -d ∈ recessionCone C) :
    recessionCone (L '' C) = L '' recessionCone C := by
  refine Subset.antisymm ?_ (image_recessionCone_subset L C)
  obtain ⟨D, hsub, hD, hDc, hDv, himg, hzero⟩ := exists_recessionCone_slice L hne hc hv hker
  rw [himg]
  intro d hd
  obtain ⟨x, hx⟩ := hD
  choose u hu hLu using fun n : ℕ =>
    hd (L x) (mem_image_of_mem L hx) ((n : ℝ) + 1) (by positivity)
  -- Rescale the lifted ray about `x`. The rescaled points all belong to one
  -- compact fiber, so the original lifts grow at most linearly in `n + 1`.
  let a (n : ℕ) := ((n : ℝ) + 1)⁻¹
  let z (n : ℕ) := (1 - a n) • x + a n • u n
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hz (n : ℕ) : z n ∈ D ∩ L ⁻¹' {L x + d} := by
    have hle : a n ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg n))
    refine ⟨hDv hx (hu n) (sub_nonneg.mpr hle) (ha n) (sub_add_cancel _ _), ?_⟩
    change L ((1 - a n) • x + a n • u n) = L x + d
    rw [map_add, map_smul, map_smul, hLu, smul_add, sub_smul, one_smul, ← add_assoc,
      sub_add_cancel]
    exact congrArg (L x + ·) (inv_smul_smul₀ (by positivity : (n : ℝ) + 1 ≠ 0) d)
  have hk := isCompact_lift L hDc hDv hzero isClosed_singleton (convex_singleton (L x + d))
    Bornology.isBounded_singleton
  obtain ⟨w, hw, φ, hφ, hlim⟩ := hk.tendsto_subseq hz
  have hLw : L w = L x + d := hw.2
  refine ⟨w - x, ?_, by rw [map_sub, hLw, add_sub_cancel_left]⟩
  have ha₀ : Tendsto a atTop (𝓝 0) := by
    simpa only [a, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hφ₀ := ha₀.comp hφ.tendsto_atTop
  refine mem_recessionCone_of_tendsto_smul hc hv (u := u ∘ φ) (fun n => hsub (hu (φ n)))
    (fun n => ha (φ n)) hφ₀ ?_
  have h := hlim.sub ((hφ₀.const_sub 1).smul_const x)
  simpa only [Function.comp_apply, z, sub_zero, one_smul, add_sub_cancel_left] using h

end Optimlib
