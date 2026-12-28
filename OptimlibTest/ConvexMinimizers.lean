/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

open Bornology Filter Set Topology

namespace Optimlib.Examples

theorem strictConvexOn_sq_Ici_zero :
    StrictConvexOn ℝ (Ici 0) (fun x : ℝ => x ^ 2) := by
  simpa only [Real.rpow_two] using strictConvexOn_rpow (show (1 : ℝ) < 2 by norm_num)

/-- Projection maps recover the epigraph; a constant bound gives a sublevel set. -/
theorem convex_sq_epigraph_and_sublevel (c : ℝ) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ p.1 ^ 2 ≤ p.2} ∧
      Convex ℝ {x : ℝ | x ∈ Icc 0 1 ∧ x ^ 2 ≤ c} := by
  have hf := strictConvexOn_sq_Ici_zero.convexOn.subset Icc_subset_Ici_self (convex_Icc 0 1)
  exact ⟨convex_affine_sublevel (X := ℝ × ℝ) hf AffineMap.fst AffineMap.snd,
    convex_affine_sublevel hf (AffineMap.id ℝ ℝ) (AffineMap.const ℝ ℝ c)⟩

theorem not_convexOn_neg_sq :
    ¬ ConvexOn ℝ (Icc 0 1) (fun x : ℝ => -(x ^ 2)) := by
  intro hf
  have hh : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h := hf.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hh hh
    (by norm_num)
  norm_num at h

theorem not_convex_neg_sq_epigraph :
    ¬ Convex ℝ {p : ℝ × ℝ | p.1 ∈ Icc 0 1 ∧ -(p.1 ^ 2) ≤ p.2} :=
  fun h => not_convexOn_neg_sq (convexOn_of_convex_epigraph h)

theorem not_convex_neg_sq_sublevel :
    ¬ Convex ℝ {x : ℝ | x ∈ Icc (-1) 1 ∧ -(x ^ 2) ≤ -1} := by
  intro h
  have hm := h (x := -1) (y := 1) (a := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at hm

/-- Convexity alone permits distinct minimizers. -/
theorem constant_minimizers_not_subsingleton :
    Convex ℝ (minimizers (fun _ : ℝ => 0) (Icc 0 1)) ∧
      ¬ (minimizers (fun _ : ℝ => 0) (Icc 0 1)).Subsingleton := by
  refine ⟨convex_minimizers (convexOn_const _ (convex_Icc _ _)), ?_⟩
  intro h
  apply (zero_ne_one : (0 : ℝ) ≠ 1)
  exact h (mem_minimizers_iff.mpr ⟨left_mem_Icc.mpr zero_le_one, by simp [isMinOn_iff]⟩)
    (mem_minimizers_iff.mpr ⟨right_mem_Icc.mpr zero_le_one, by simp [isMinOn_iff]⟩)

/-- One compact sublevel suffices even though the feasible ray is unbounded. -/
theorem id_minimizers_nonempty_Ici :
    (minimizers id (Ici (0 : ℝ))).Nonempty :=
  minimizers_nonempty_of_isCompact_sublevel (c := 1) isCompact_Icc
    ⟨0, self_mem_Ici, zero_le_one⟩ continuous_id.continuousOn.lowerSemicontinuousOn

theorem finiteDimensional_minimizers_nonempty {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {S : Set E}
    (hS : IsClosed S) (hne : S.Nonempty) (hf : LowerSemicontinuousOn f S)
    (hcoercive : Tendsto f (cobounded E ⊓ 𝓟 S) atTop) : (minimizers f S).Nonempty :=
  minimizers_nonempty_of_coercive hS hne hf hcoercive

theorem sq_coercive : Tendsto (fun x : ℝ => x ^ 2) (cobounded ℝ) atTop := by
  simpa only [Function.comp_def, Real.norm_eq_abs, sq_abs] using
    (tendsto_pow_atTop (show 2 ≠ 0 by norm_num)).comp (tendsto_norm_cobounded_atTop (E := ℝ))

theorem sq_unique_local_minimizer_Ici :
    ∃! x, x ∈ localMinimizers (fun y : ℝ => y ^ 2) (Ici 0) := by
  rw [localMinimizers_eq_minimizers strictConvexOn_sq_Ici_zero.convexOn]
  obtain ⟨x, hx⟩ := finiteDimensional_minimizers_nonempty (isClosed_Ici (a := (0 : ℝ))) nonempty_Ici
    (continuousOn_pow 2).lowerSemicontinuousOn (sq_coercive.mono_left inf_le_left)
  exact ⟨x, hx, fun _ hy => minimizers_subsingleton strictConvexOn_sq_Ici_zero hy hx⟩

theorem sq_optimalValue_Ioo : optimalValue (fun x : ℝ => x ^ 2) (Ioo 0 1) = 0 := by
  have ht : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousWithinAt (x := (0 : ℝ)) (s := Ioi 0)).tendsto
  refine le_antisymm ?_ (le_optimalValue_iff.mpr fun x _ => EReal.coe_nonneg.mpr (sq_nonneg x))
  rw [← EReal.coe_zero]
  exact ge_of_tendsto (EReal.tendsto_coe.mpr ht)
    (Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun _ hx => optimalValue_le _ hx)

/-- Strict convexity and even global coercivity do not ensure attainment on an open interval. -/
theorem sq_no_minimizer_Ioo :
    StrictConvexOn ℝ (Ioo 0 1) (fun x : ℝ => x ^ 2) ∧
      ¬ IsClosed (Ioo (0 : ℝ) 1) ∧ ¬ (minimizers (fun x : ℝ => x ^ 2) (Ioo 0 1)).Nonempty := by
  have hnone : ¬ (minimizers (fun x : ℝ => x ^ 2) (Ioo 0 1)).Nonempty := by
    rintro ⟨x, hx⟩
    obtain ⟨hx, heq⟩ := mem_minimizers_iff_optimalValue.mp hx
    rw [sq_optimalValue_Ioo] at heq
    exact (EReal.coe_pos.mpr (sq_pos_of_pos hx.1)).ne heq
  refine ⟨strictConvexOn_sq_Ici_zero.subset (fun _ hx => hx.1.le) (convex_Ioo _ _), ?_, hnone⟩
  exact fun hc => hnone (minimizers_nonempty_of_coercive hc (nonempty_Ioo.mpr zero_lt_one)
    (continuousOn_pow 2).lowerSemicontinuousOn (sq_coercive.mono_left inf_le_left))

end Optimlib.Examples

#print axioms Optimlib.minimizers_nonempty_of_isCompact_sublevel
#print axioms Optimlib.isCompact_sublevel_of_coercive
#print axioms Optimlib.minimizers_nonempty_of_coercive
#print axioms Optimlib.convex_affine_sublevel
#print axioms Optimlib.convex_minimizers
#print axioms Optimlib.minimizers_subsingleton
#print axioms Optimlib.localMinimizers_eq_minimizers
#print axioms Optimlib.Examples.strictConvexOn_sq_Ici_zero
#print axioms Optimlib.Examples.convex_sq_epigraph_and_sublevel
#print axioms Optimlib.Examples.not_convexOn_neg_sq
#print axioms Optimlib.Examples.not_convex_neg_sq_epigraph
#print axioms Optimlib.Examples.not_convex_neg_sq_sublevel
#print axioms Optimlib.Examples.constant_minimizers_not_subsingleton
#print axioms Optimlib.Examples.id_minimizers_nonempty_Ici
#print axioms Optimlib.Examples.finiteDimensional_minimizers_nonempty
#print axioms Optimlib.Examples.sq_coercive
#print axioms Optimlib.Examples.sq_unique_local_minimizer_Ici
#print axioms Optimlib.Examples.sq_optimalValue_Ioo
#print axioms Optimlib.Examples.sq_no_minimizer_Ioo
