/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ComplementarityNormal
public import Optimlib.Cone.SecondOrder.ComplementaritySecondOrderTangent
public import Optimlib.Cone.SecondOrder.ComplementarityTangentAddition
public import Optimlib.Convex.Conjugate

/-!
# Support of the second-order tangent set

Use the Hilbert product for the support function and the ordinary product
for the six geometric descriptions. The change of norm preserves convergence.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "Ω" => socComplementaritySet E
local notation "Ω₂" => socComplementarityPairs E
local notation "pair" => WithLp.toLp 2

theorem mem_secondOrderTangentSet_socComplementarityPairs_iff (x y d w p q : V) :
    pair (p, q) ∈ secondOrderTangentSet Ω₂ (pair (x, y)) (pair (d, w)) ↔
      (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) := by
  constructor
  · rintro ⟨t, ht, u, hu, hm⟩
    exact ⟨t, ht, WithLp.ofLp ∘ u, ((WithLp.prod_continuous_ofLp 2 V V).tendsto _).comp hu, hm⟩
  · rintro ⟨t, ht, u, hu, hm⟩
    exact ⟨t, ht, WithLp.toLp 2 ∘ u, ((WithLp.prod_continuous_toLp 2 V V).tendsto _).comp hu, hm⟩

/-- Support of the acceleration set; the value is the supremum over actual accelerations. -/
def socSecondSupport (x y d w u v : V) : EReal :=
  supportFunction (secondOrderTangentSet Ω₂ (pair (x, y)) (pair (d, w))) (pair (u, v))

variable {x y d w u v : WithLp 2 (ℝ × E)}

/-- A real upper bound and one attaining pair suffice. No convexity is needed. -/
theorem socSecondSupport_eq_of_max {r : ℝ}
    (hub : ∀ p q : V, (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) →
      ⟪u, p⟫ + ⟪v, q⟫ ≤ r)
    (he : ∃ p q : V, (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ∧
      ⟪u, p⟫ + ⟪v, q⟫ = r) :
    socSecondSupport x y d w u v = (r : EReal) := by
  unfold socSecondSupport supportFunction
  apply le_antisymm
  · refine iSup_le fun z => iSup_le fun hz => EReal.coe_le_coe_iff.mpr ?_
    obtain ⟨⟨p,q⟩⟩ := z
    rw [WithLp.prod_inner_apply]
    exact hub p q ((mem_secondOrderTangentSet_socComplementarityPairs_iff x y d w p q).mp hz)
  · obtain ⟨p,q,h,e⟩ := he
    refine le_iSup_of_le (pair (p, q)) (le_iSup_of_le
      ((mem_secondOrderTangentSet_socComplementarityPairs_iff x y d w p q).mpr h)
        (EReal.coe_le_coe_iff.mpr ?_))
    rw [WithLp.prod_inner_apply]
    exact e.ge

/-- Equal accelerations reduce the projection criterion to evaluation at zero. -/
theorem exists_mem_secondOrderTangentSet_socComplementaritySet [CompleteSpace E]
    (hxy : (x, y) ∈ Ω) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    ∃ p q : V, (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) := by
  let p := socProjectionSecondDirectionalDeriv (x - y) (d - w) 0
  exact ⟨p, p, (mem_secondOrderTangentSet_socComplementaritySet_iff hxy hdw p p).mpr
    (by rw [sub_self])⟩
variable [FiniteDimensional ℝ E]

theorem socSecondSupport_interior_left (hx : ‖x.snd‖ < x.fst)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, 0))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (x, 0))) :
    socSecondSupport x 0 d w u v = 0 := by
  obtain rfl := (mem_posTangentConeAt_socComplementaritySet_interior_left hx d w).mp hdw
  obtain rfl := (mem_regularNormalConeAt_socComplementarityPairs_interior_left hx u v).mp hn
  rw [← EReal.coe_zero]
  refine socSecondSupport_eq_of_max ?_ ⟨0, 0,
    (mem_secondOrderTangentSet_socComplementaritySet_interior_left hx d 0 0).mpr rfl, by simp⟩
  intro p q hpq
  rw [(mem_secondOrderTangentSet_socComplementaritySet_interior_left hx d p q).mp hpq]
  simp

theorem socSecondSupport_interior_right (hy : ‖y.snd‖ < y.fst)
    (hdw : (d, w) ∈ posTangentConeAt Ω (0, y))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (0, y))) :
    socSecondSupport 0 y d w u v = 0 := by
  obtain rfl := (mem_posTangentConeAt_socComplementaritySet_interior_right hy d w).mp hdw
  obtain rfl := (mem_regularNormalConeAt_socComplementarityPairs_interior_right hy u v).mp hn
  rw [← EReal.coe_zero]
  refine socSecondSupport_eq_of_max ?_ ⟨0, 0,
    (mem_secondOrderTangentSet_socComplementaritySet_interior_right hy w 0 0).mpr rfl, by simp⟩
  intro p q hpq
  rw [(mem_secondOrderTangentSet_socComplementaritySet_interior_right hy w p q).mp hpq]
  simp

/-- At the vertex, a supporting normal orthogonal to the velocity also
supports the complementarity set at that velocity. This handles all six
possible tangent cones there without convexifying the set. -/
theorem socSecondSupport_zero (hdw : (d, w) ∈ posTangentConeAt Ω (0, 0))
    (hn : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (0, 0)))
    (ho : ⟪u,d⟫ + ⟪v,w⟫ = 0) :
    socSecondSupport 0 0 d w u v = 0 := by
  have hv := (mem_posTangentConeAt_socComplementaritySet_zero d w).mp hdw
  have hz : ((0 : V), (0 : V)) ∈ Ω := ⟨(secondOrderCone E).zero_mem,
    (secondOrderCone E).zero_mem, by simp⟩
  have hs := (mem_regularNormalConeAt_socComplementarityPairs_iff hz u v).mp hn
  have hn' : pair (u, v) ∈ regularNormalConeAt Ω₂ (pair (d, w)) := by
    refine ⟨hv, fun ε he => ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz'
    have hle := hs z.fst z.snd ((mem_posTangentConeAt_socComplementaritySet_zero _ _).mpr hz')
    apply le_trans _ (mul_nonneg he.le (norm_nonneg _))
    rw [inner_sub_right, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪u, z.fst⟫ + ⟪v, z.snd⟫ - (⟪u, d⟫ + ⟪v, w⟫) ≤ 0
    rwa [ho, sub_zero]
  rw [← EReal.coe_zero]
  refine socSecondSupport_eq_of_max ?_ ⟨0, 0,
    (mem_secondOrderTangentSet_socComplementaritySet_zero hv 0 0).mpr ?_, by simp⟩
  · intro p q hpq
    exact (mem_regularNormalConeAt_socComplementarityPairs_iff hv u v).mp hn' p q
      ((mem_secondOrderTangentSet_socComplementaritySet_zero hv p q).mp hpq)
  · exact zero_mem_tangentConeAt (subset_closure hv)

end

end Optimlib
