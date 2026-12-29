/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.MinkowskiWeyl
public import Optimlib.Problem.HoffmanKruskal
import Mathlib.Analysis.Convex.Jensen

/-!
# Linear costs on polyhedra and their integer points

Nonnegative cost on recession directions reduces minimization to the finite
point generators. On an integral set, each feasible point admits an integer
competitor of no greater cost. This preserves even infinite optimal values.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise RealInnerProductSpace

namespace Optimlib

section Polyhedron

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S V : Set E} {c d : E}

/-- A negative-cost recession direction drives the value to `⊥` from any feasible point. -/
theorem optimalValue_eq_bot_of_recessionCone_neg (hne : S.Nonempty) (hd : d ∈ recessionCone S)
    (hneg : ⟪c, d⟫ < 0) : optimalValue (fun x => ⟪c, x⟫) S = ⊥ := by
  obtain ⟨x, hx⟩ := hne
  apply eq_bot_iff.mpr
  by_contra! h
  obtain ⟨p, _, hp⟩ := EReal.exists_between_coe_real h
  obtain ⟨n, hn⟩ := exists_nat_gt ((⟪c, x⟫ - p) / -⟪c, d⟫)
  have hl := EReal.coe_le_coe_iff.mp
    (le_optimalValue_iff.mp hp.le _ (hd x hx n (Nat.cast_nonneg n)))
  rw [inner_add_right, real_inner_smul_right] at hl
  linarith [(div_lt_iff₀ (neg_pos.mpr hneg)).mp hn]

/-- A linear cost bounded below on a nonempty set cannot decrease along a recession ray. -/
theorem inner_nonneg_on_recessionCone_of_bddBelow (hne : S.Nonempty)
    (hb : BddBelow ((fun x => ⟪c, x⟫) '' S)) : ∀ d ∈ recessionCone S, 0 ≤ ⟪c, d⟫ := by
  obtain ⟨p, hp⟩ := hb
  have hl : (p : EReal) ≤ optimalValue (fun x => ⟪c, x⟫) S :=
    le_optimalValue_iff.mpr fun x hx => EReal.coe_le_coe (hp ⟨x, hx, rfl⟩)
  intro d hd
  by_contra! hneg
  rw [optimalValue_eq_bot_of_recessionCone_neg hne hd hneg] at hl
  exact EReal.coe_ne_bot p (eq_bot_iff.mpr hl)

/-- For any finite point representation, a cheapest generator is optimal if all
recession directions have nonnegative cost. No extreme point is needed. -/
theorem exists_minimizer_mem_of_finite_generators (hne : S.Nonempty) (hV : V.Finite)
    (he : S = convexHull ℝ V + recessionCone S) (hd : ∀ d ∈ recessionCone S, 0 ≤ ⟪c, d⟫) :
    ∃ v ∈ V, v ∈ minimizers (fun x => ⟪c, x⟫) S := by
  have hvne : V.Nonempty := by
    rw [he] at hne
    exact convexHull_nonempty_iff.mp hne.of_add_left
  obtain ⟨v, hv, hmin⟩ := V.exists_min_image (fun x => ⟪c, x⟫) hV hvne
  refine ⟨v, hv, ?_, fun x hx => ?_⟩
  · rw [he]
    exact Set.mem_add.mpr ⟨v, subset_convexHull ℝ V hv, 0, zero_mem_recessionCone S, add_zero v⟩
  · rw [he] at hx
    obtain ⟨y, hy, d, hd', rfl⟩ := Set.mem_add.mp hx
    obtain ⟨w, hw, hle⟩ := ((innerₗ E c).concaveOn convex_univ).exists_le_of_mem_convexHull
      (Set.subset_univ V) hy
    change ⟪c, v⟫ ≤ ⟪c, y + d⟫
    rw [inner_add_right]
    exact ((hmin w hw).trans hle).trans (le_add_of_nonneg_right (hd d hd'))

variable [FiniteDimensional ℝ E]

/-- A nonnegative cost on the recession cone gives attainment by Minkowski–Weyl. -/
theorem IsPolyhedralSet.minimizers_inner_nonempty (hS : IsPolyhedralSet S) (hne : S.Nonempty)
    (hd : ∀ d ∈ recessionCone S, 0 ≤ ⟪c, d⟫) : (minimizers (fun x => ⟪c, x⟫) S).Nonempty := by
  obtain ⟨V, hV, he⟩ := hS.exists_finite_convexHull_add_recessionCone hne
  obtain ⟨v, _, hv⟩ := exists_minimizer_mem_of_finite_generators hne hV he hd
  exact ⟨v, hv⟩

/-- The recession test for a lower bound on a nonempty polyhedron. -/
theorem IsPolyhedralSet.bddBelow_inner_iff (hS : IsPolyhedralSet S) (hne : S.Nonempty) (c : E) :
    BddBelow ((fun x => ⟪c, x⟫) '' S) ↔ ∀ d ∈ recessionCone S, 0 ≤ ⟪c, d⟫ := by
  refine ⟨inner_nonneg_on_recessionCone_of_bddBelow hne, fun hd => ?_⟩
  obtain ⟨x, hx⟩ := hS.minimizers_inner_nonempty hne hd
  refine ⟨⟪c, x⟫, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hx.2 hy

end Polyhedron

open IntegerPolyhedron

variable {m n : Type*} [Fintype n] {S : Set (EuclideanSpace ℝ n)} {c : EuclideanSpace ℝ n}

/-- A finite convex combination cannot beat all the integer points in its support. -/
theorem IntegerPolyhedron.Integral.exists_integer_le (hS : Integral S) (c : EuclideanSpace ℝ n)
    {x : EuclideanSpace ℝ n} (hx : x ∈ S) : ∃ z ∈ Z S, ⟪c, ι z⟫ ≤ ⟪c, x⟫ := by
  rw [show S = _ from hS] at hx
  obtain ⟨_, ⟨z, hz, rfl⟩, hle⟩ := ((innerₗ _ c).concaveOn convex_univ).exists_le_of_mem_convexHull
    (Set.subset_univ _) hx
  exact ⟨z, hz, hle⟩

/-- The LP and IP values agree on an integral set, even for infeasibility or unboundedness. -/
theorem optimalValue_eq_integer_of_integral (hS : Integral S) (c : EuclideanSpace ℝ n) :
    optimalValue (fun x => ⟪c, x⟫) S = optimalValue (fun z => ⟪c, ι z⟫) (Z S) := by
  refine le_antisymm (le_optimalValue_iff.mpr fun z hz => optimalValue_le _ (mem_Z_iff.mp hz)) ?_
  refine le_optimalValue_iff.mpr fun x hx => ?_
  obtain ⟨z, hz, hle⟩ := hS.exists_integer_le c hx
  exact (optimalValue_le _ hz).trans (EReal.coe_le_coe hle)

/-- If a linear minimum is attained on an integral set, some minimizer is integral. -/
theorem exists_integer_minimizer_of_integral (hS : Integral S)
    (hmin : (minimizers (fun x => ⟪c, x⟫) S).Nonempty) :
    ∃ z ∈ Z S, ι z ∈ minimizers (fun x => ⟪c, x⟫) S := by
  obtain ⟨x, hx⟩ := hmin
  obtain ⟨z, hz, hle⟩ := hS.exists_integer_le c hx.1
  exact ⟨z, hz, mem_Z_iff.mp hz, fun y hy => hle.trans (hx.2 hy)⟩

/-- On a compact nonempty integral set every linear cost has an integer minimizer. -/
theorem exists_integer_minimizer_of_integral_of_isCompact (hS : Integral S)
    (hc : IsCompact S) (hne : S.Nonempty) (c : EuclideanSpace ℝ n) :
    ∃ z ∈ Z S, ι z ∈ minimizers (fun x => ⟪c, x⟫) S :=
  exists_integer_minimizer_of_integral hS
    (minimizers_nonempty_of_isCompact hc hne (continuous_const.inner continuous_id).continuousOn)

/-- A finite optimal value on an integral polyhedron is attained by a common optimizer. -/
theorem exists_integer_minimizer_of_integral_of_finite (hS : Integral S)
    (hP : IsPolyhedralSet S) {p : ℝ} (hp : optimalValue (fun x => ⟪c, x⟫) S = p) :
    ∃ z ∈ minimizers (fun w => ⟪c, ι w⟫) (Z S),
      ι z ∈ minimizers (fun x => ⟪c, x⟫) S ∧ ⟪c, ι z⟫ = p := by
  have hne : S.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, optimalValue_empty] at hp
    exact EReal.coe_ne_top p hp.symm
  have hb : BddBelow ((fun x => ⟪c, x⟫) '' S) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mp (le_optimalValue_iff.mp hp.ge x hx)
  obtain ⟨z, hz, hm⟩ := exists_integer_minimizer_of_integral hS
    (hP.minimizers_inner_nonempty hne ((hP.bddBelow_inner_iff hne c).mp hb))
  exact ⟨z, ⟨hz, fun w hw => hm.2 (mem_Z_iff.mp hw)⟩, hm,
    EReal.coe_eq_coe_iff.mp ((mem_minimizers_iff_optimalValue.mp hm).2.symm.trans hp)⟩

/-- A finite relaxation is exact when it also lists every integer point of the integral set. -/
theorem IsIntegerRelaxation.optimalValue_eq_integer {T : Finset (n → ℤ)} {R : Set (n → ℝ)}
    (h : IsIntegerRelaxation T R) (hi : Integral (WithLp.toLp 2 '' R))
    (hcomplete : Z (WithLp.toLp 2 '' R) ⊆ (T : Set (n → ℤ))) (c : EuclideanSpace ℝ n) :
    optimalValue (fun x => ⟪c, WithLp.toLp 2 x⟫) R = optimalValue (fun z => ⟪c, ι z⟫) T := by
  refine le_antisymm (h.optimalValue_le_integer (fun x => ⟪c, WithLp.toLp 2 x⟫)) ?_
  refine le_optimalValue_iff.mpr fun x hx => ?_
  obtain ⟨z, hz, hle⟩ := hi.exists_integer_le c (Set.mem_image_of_mem _ hx)
  exact (optimalValue_le _ (hcomplete hz)).trans (EReal.coe_le_coe hle)

variable [Fintype m] {A : Matrix m n ℤ} {b : m → ℤ}

/-- Total unimodularity gives equality of the two extended values for every integer RHS. -/
theorem optimalValue_eq_integer_of_tu (hA : A.IsTotallyUnimodular) (b : m → ℤ)
    (c : EuclideanSpace ℝ n) :
    optimalValue (fun x => ⟪c, x⟫) (P A b) = optimalValue (fun z => ⟪c, ι z⟫) (Z (P A b)) :=
  optimalValue_eq_integer_of_integral ((hoffmanKruskal A).mp hA b) c

/-- A feasible, bounded-below TU relaxation has an integer optimum, even on an unbounded set. -/
theorem exists_integer_minimizer_of_tu (hA : A.IsTotallyUnimodular) (hne : (P A b).Nonempty)
    (hb : BddBelow ((fun x => ⟪c, x⟫) '' P A b)) :
    ∃ z ∈ Z (P A b), ι z ∈ minimizers (fun x => ⟪c, x⟫) (P A b) :=
  exists_integer_minimizer_of_integral ((hoffmanKruskal A).mp hA b)
    ((isPolyhedralSet_P A b).minimizers_inner_nonempty hne
      (inner_nonneg_on_recessionCone_of_bddBelow hne hb))

end Optimlib
