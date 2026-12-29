module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension

public section

set_option autoImplicit false

open Set

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {C : Set H} {y : H}

theorem mem_convexHull_iff_finrank :
    y ∈ convexHull ℝ C ↔
      ∃ (w : Fin (Module.finrank ℝ H + 1) → ℝ) (z : Fin (Module.finrank ℝ H + 1) → H),
        (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, z i ∈ C) ∧ ∑ i, w i • z i = y := by
  constructor
  · intro hy
    obtain ⟨z₀, hz₀⟩ := convexHull_nonempty_iff.mp (show (convexHull ℝ C).Nonempty
      from ⟨y, hy⟩)
    obtain ⟨ι, _, z, w, hz, hi, hw, hw1, hsum⟩ := eq_pos_convex_span_of_mem_convexHull hy
    let J := Fin (Module.finrank ℝ H + 1)
    obtain ⟨e⟩ : Nonempty (ι ↪ J) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin]
      exact hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1))
    let W : J → ℝ := Function.extend e w 0
    let Z : J → H := Function.extend e z (fun _ => z₀)
    have hW (i : ι) : W (e i) = w i := e.injective.extend_apply _ _ _
    have hZ (i : ι) : Z (e i) = z i := e.injective.extend_apply _ _ _
    have h0 (j : J) (hj : j ∉ range e) : W j = 0 := Function.extend_apply' _ _ _ hj
    refine ⟨W, Z, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        exact (hW i).symm ▸ (hw i).le
      · exact le_of_eq (h0 j hj).symm
    · exact (Fintype.sum_of_injective e e.injective w W h0 fun i => (hW i).symm).symm.trans hw1
    · intro j
      by_cases hj : j ∈ range e
      · obtain ⟨i, rfl⟩ := hj
        rw [hZ]
        exact hz (mem_range_self i)
      · rw [show Z j = z₀ from Function.extend_apply' _ _ _ hj]
        exact hz₀
    · refine Eq.trans (Fintype.sum_of_injective e e.injective (fun i => w i • z i)
        (fun j => W j • Z j) ?_ ?_).symm hsum
      · intro j hj
        rw [h0 j hj, zero_smul]
      · intro i
        rw [hW, hZ]
  · rintro ⟨w, z, hw, hw1, hz, rfl⟩
    exact (convex_convexHull ℝ C).sum_mem (fun i _ => hw i) hw1
      fun i _ => subset_convexHull ℝ C (hz i)

theorem isCompact_convexHull (hC : IsCompact C) : IsCompact (convexHull ℝ C) := by
  let J := Fin (Module.finrank ℝ H + 1)
  have cw : IsCompact {w : J → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1} := by
    rw [ofPred_and, ofPred_forall, ← Convexity.StdSimplex.range_toFun_comp_weights]
    exact isCompact_range (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ J).continuous
  have cz : IsCompact {z : J → H | ∀ i, z i ∈ C} := isCompact_pi_infinite fun _ => hC
  let p : (J → ℝ) × (J → H) → H := fun q => ∑ i, q.1 i • q.2 i
  convert (cw.prod cz).image (show Continuous p by unfold p; fun_prop) using 1
  ext y
  rw [mem_convexHull_iff_finrank]
  constructor
  · rintro ⟨w, z, hw, hs, hz, rfl⟩
    exact ⟨(w, z), ⟨⟨hw, hs⟩, hz⟩, rfl⟩
  · rintro ⟨⟨w, z⟩, ⟨⟨hw, hs⟩, hz⟩, rfl⟩
    exact ⟨w, z, hw, hs, hz, rfl⟩

end Optimlib
