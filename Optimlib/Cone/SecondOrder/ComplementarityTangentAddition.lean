/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityLineality
public import Optimlib.Cone.SecondOrder.ComplementaritySecondOrderTangent
import Mathlib.Tactic.Module

/-!
# Translation of second-order tangent sets by tangent lineality

Chen, Ye, Zhang and Zhou (2019), Proposition 5.3, in lineality form. For two nonzero
points the first-order coupling is the homogeneous part of the acceleration equation.
At a single nonzero boundary point the translation preserves the curvature bound
and its equality case.
-/

@[expose] public section

noncomputable section

open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E

-- Equation (30): eliminate the scalar multiplier using its first coordinate.
private theorem homogeneous_coupling {x y u v : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst)
    (hc : ∃ c : ℝ, x.fst • socReflect v - y.fst • u = c • x) :
    x.fst • v.snd + y.fst • u.snd = -(v.fst • x.snd) - u.fst • y.snd := by
  obtain ⟨c, hc⟩ := hc
  have h₁ : x.fst * v.fst - y.fst * u.fst = c * x.fst := congrArg WithLp.fst hc
  have h₂ : x.fst • (-v.snd) - y.fst • u.snd = c • x.snd := congrArg WithLp.snd hc
  have h₃ : x.fst • y.snd = y.fst • (-x.snd) := by
    have hs : y.snd = (y.fst / x.fst) • (-x.snd) :=
      congrArg WithLp.snd (socComplementarity_boundary hxy hx hy).2.2
    rw [hs, smul_smul, mul_div_cancel₀ _ hx.ne']
  apply smul_right_injective E hx.ne'
  linear_combination (norm := module) h₁ • x.snd - x.fst • h₂ + u.fst • h₃

variable [CompleteSpace E]

private theorem tangent_orthogonal {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    ⟪socReflect x, d⟫ = 0 := by
  have hd := ((mem_posTangentConeAt_socComplementaritySet_both hxy hx hy d w).mp hdw).1
  rw [real_inner_comm, (socComplementarity_boundary hxy hx hy).2.2, real_inner_smul_left,
    mul_eq_zero_iff_left (div_pos hy hx).ne'] at hd
  exact hd

private theorem add_frontier {x y d w p u v : V} (hxy : (x, y) ∈ Ω)
    (hx : 0 < x.fst) (hy : 0 < y.fst) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y))
    (huv : (u, v) ∈ posTangentConeAt Ω (x, y))
    (hp : p ∈ frontier (secondOrderTangentSet (secondOrderCone E : Set V) x d)) :
    p + u ∈ frontier (secondOrderTangentSet (secondOrderCone E : Set V) x d) := by
  have hxb := (socComplementarity_boundary hxy hx hy).1
  have hd := tangent_orthogonal hxy hx hy hdw
  have hu := tangent_orthogonal hxy hx hy huv
  simpa only [mem_frontier_secondOrderTangentSet_soc_boundary hxb hx hd,
    inner_add_right, hu, add_zero] using hp

private theorem add_boundary {x d w p q u : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hu : ⟪socReflect x, u⟫ = 0) (h : socBoundarySecondCondition x d w p q) :
    socBoundarySecondCondition x d w (p + u) q := by
  rcases h with ⟨hd, hw, hq⟩ | ⟨hd, hw, hpq⟩ | ⟨hd, hw, hpq⟩
  · exact .inl ⟨hd, hw, hq⟩
  · refine .inr (.inl ⟨hd, hw, ?_⟩)
    simpa only [mem_secondOrderTangentSet_soc_boundary hx hp hd,
      mem_frontier_secondOrderTangentSet_soc_boundary hx hp hd, inner_add_right, hu, add_zero]
      using hpq
  · refine .inr (.inr ⟨hd, hw, ?_⟩)
    simpa only [mem_frontier_secondOrderTangentSet_soc_boundary hx hp hd, inner_add_right,
      hu, add_zero] using hpq

/-- Adding a bidirectional tangent direction to a feasible acceleration preserves
second-order tangency along the same velocity. -/
theorem add_mem_secondOrderTangentSet_socComplementaritySet {x y d w : V}
    (hxy : (x, y) ∈ Ω) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) {a b : V × V}
    (ha : a ∈ secondOrderTangentSet Ω (x, y) (d, w)) (hb : b ∈ socTangentLineality x y) :
    a + b ∈ secondOrderTangentSet Ω (x, y) (d, w) := by
  obtain ⟨p, q⟩ := a
  obtain ⟨u, v⟩ := b
  rw [Prod.mk_add_mk]
  rw [mem_secondOrderTangentSet_socComplementaritySet_cases hxy hdw] at ha ⊢
  rcases ha with ⟨hx, rfl, hq⟩ | ⟨rfl, hy, hp⟩ | ⟨hx, hy, hp, hq, he⟩ |
    ⟨hx, hx', rfl, ha⟩ | ⟨rfl, hy, hy', ha⟩ | ⟨rfl, rfl, ha⟩
  · refine .inl ⟨hx, rfl, ?_⟩
    rw [hq, zero_add]
    exact (mem_socTangentLineality_interior_left hx u v).mp hb
  · refine .inr (.inl ⟨rfl, hy, ?_⟩)
    rw [hp, zero_add]
    exact (mem_socTangentLineality_interior_right hy u v).mp hb
  · refine .inr (.inr (.inl ⟨hx, hy, ?_, ?_, ?_⟩))
    · exact add_frontier hxy hx hy hdw hb.1 hp
    · exact add_frontier ((mem_socComplementaritySet_swap x y).mpr hxy) hy hx
        ((mem_posTangentConeAt_socComplementaritySet_swap x y d w).mpr hdw)
        ((mem_posTangentConeAt_socComplementaritySet_swap x y u v).mpr hb.1) hq
    · have hc := ((mem_socTangentLineality_both hxy hx hy u v).mp hb).2.2
      have hh := homogeneous_coupling hxy hx hy hc
      simp only [WithLp.add_fst, WithLp.add_snd]
      linear_combination (norm := module) he - hh
  · obtain ⟨hu, rfl⟩ := (mem_socTangentLineality_left hx hx' u v).mp hb
    rw [add_zero]
    exact .inr (.inr (.inr (.inl ⟨hx, hx', rfl, add_boundary hx hx' hu ha⟩)))
  · obtain ⟨rfl, hv⟩ := (mem_socTangentLineality_right hy hy' u v).mp hb
    rw [add_zero]
    exact .inr (.inr (.inr (.inr (.inl ⟨rfl, hy, hy', add_boundary hy hy' hv ha⟩))))
  · obtain ⟨rfl, rfl⟩ := (mem_socTangentLineality_zero u v).mp hb
    rw [add_zero, add_zero]
    exact .inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, ha⟩))))

/-- Chen, Ye, Zhang and Zhou (2019), Proposition 5.3, with the lineality space of
`T` as the second summand. -/
theorem secondOrderTangentSet_socComplementaritySet_add_lineality {x y d w : V}
    (hxy : (x, y) ∈ Ω) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    secondOrderTangentSet Ω (x, y) (d, w) + socTangentLineality x y =
      secondOrderTangentSet Ω (x, y) (d, w) := by
  refine Set.Subset.antisymm (Set.add_subset_iff.mpr ?_)
    (Set.subset_add_left _ (zero_mem_socTangentLineality hxy))
  exact fun _ ha _ hb => add_mem_secondOrderTangentSet_socComplementaritySet hxy hdw ha hb

end Optimlib
