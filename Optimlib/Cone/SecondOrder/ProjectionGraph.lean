/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.TangentCriterion
public import Optimlib.Variational.Coderivative

/-!
# The graph of the Lorentz cone projection

Use the Euclidean product norm for normal cones. The complementarity coordinates
`(x,y)` correspond to graph coordinates `(x-y,x)`. The coderivative convention
puts a minus sign on the second component of a graph normal.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace Topology
open Filter

namespace Optimlib

/-- Tangent vectors transform by the same linear change of coordinates as the base point. -/
theorem mem_posTangentConeAt_image_iff {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (e : X ≃L[ℝ] Y) {S : Set X} {x : X}
    (hx : x ∈ S) (d : X) :
    e d ∈ posTangentConeAt (e '' S) (e x) ↔ d ∈ posTangentConeAt S x := by
  rw [mem_posTangentConeAt_iff_exists_tendsto (Set.mem_image_of_mem e hx),
    mem_posTangentConeAt_iff_exists_tendsto hx]
  constructor
  · rintro ⟨t, ht, v, hv, h⟩
    refine ⟨t, ht, e.symm ∘ v, (e.symm_apply_apply d) ▸ ?_, ?_⟩
    · exact (e.symm.continuous.tendsto _).comp hv
    · filter_upwards [h] with n hn
      rw [e.image_eq_preimage_symm, Set.mem_preimage, map_add, map_smul, e.symm_apply_apply] at hn
      exact hn
  · rintro ⟨t, ht, v, hv, h⟩
    refine ⟨t, ht, e ∘ v, (e.continuous.tendsto _).comp hv, ?_⟩
    filter_upwards [h] with n hn
    exact ⟨_, hn, by rw [map_add, map_smul]; rfl⟩

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- From a pair to a projection input and output. -/
noncomputable def projectionGraphEquiv (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] : WithLp 2 (H × H) ≃L[ℝ] WithLp 2 (H × H) where
  toFun p := WithLp.toLp 2 (p.fst - p.snd, p.fst)
  invFun p := WithLp.toLp 2 (p.snd, p.snd - p.fst)
  map_add' p q := WithLp.ofLp_injective 2 (Prod.ext (add_sub_add_comm p.fst q.fst p.snd q.snd) rfl)
  map_smul' a p := WithLp.ofLp_injective 2 (Prod.ext (smul_sub a p.fst p.snd).symm rfl)
  left_inv p := WithLp.ofLp_injective 2 (Prod.ext rfl (sub_sub_cancel p.fst p.snd))
  right_inv p := WithLp.ofLp_injective 2 (Prod.ext (sub_sub_cancel p.snd p.fst) rfl)

theorem projectionGraphEquiv_adjoint (a b : H) :
    (projectionGraphEquiv H).toContinuousLinearMap.adjoint (WithLp.toLp 2 (a, b)) =
      WithLp.toLp 2 (a + b, -a) := by
  apply ext_inner_right ℝ
  intro p
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪WithLp.toLp 2 (a, b), WithLp.toLp 2 (p.fst - p.snd, p.fst)⟫ = _
  simp only [WithLp.prod_inner_apply, inner_sub_right, inner_add_left,
    inner_neg_left]
  change ⟪a, p.fst⟫ - ⟪a, p.snd⟫ + ⟪b, p.fst⟫ = ⟪a, p.fst⟫ + ⟪b, p.fst⟫ + -⟪a, p.snd⟫
  ring

end

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "V" => WithLp 2 (ℝ × E)
local notation "P" => coneProjection (secondOrderCone E)
local notation "G" => setValuedGraph (fun z => {P z})

/-- The same complementary pairs in the Hilbert product, for use with inner-product normals. -/
def socComplementarityPairs (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Set (WithLp 2 (WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E))) :=
  {p | p.ofLp ∈ socComplementaritySet E}

def socProjectionRegularCoderivative (z v : V) : Set V :=
  regularCoderivative (fun a => {P a}) z (P z) v

def socProjectionLimitingCoderivative (z v : V) : Set V :=
  limitingCoderivative (fun a => {P a}) z (P z) v

theorem image_socComplementarityPairs :
    (projectionGraphEquiv V) '' socComplementarityPairs E = G := by
  rw [ContinuousLinearEquiv.image_eq_preimage_symm]
  ext p
  change (p.snd, p.snd - p.fst) ∈ socComplementaritySet E ↔ p.snd = P p.fst
  rw [mem_socComplementaritySet_iff, sub_sub_cancel, eq_comm]

theorem mem_socProjectionRegularCoderivative_iff_normal {x y : V}
    (hxy : (x, y) ∈ socComplementaritySet E) (u v : V) :
    u ∈ socProjectionRegularCoderivative (x - y) v ↔
      WithLp.toLp 2 (u - v, -u) ∈ regularNormalConeAt (socComplementarityPairs E)
        (WithLp.toLp 2 (x, y)) := by
  rw [socProjectionRegularCoderivative, mem_regularCoderivative_iff,
    (mem_socComplementaritySet_iff x y).mp hxy, ← image_socComplementarityPairs]
  change _ ∈ regularNormalConeAt _ ((projectionGraphEquiv V) (WithLp.toLp 2 (x, y))) ↔ _
  rw [mem_regularNormalConeAt_image_iff, projectionGraphEquiv_adjoint, sub_eq_add_neg]

theorem mem_socProjectionLimitingCoderivative_iff_normal {x y : V}
    (hxy : (x, y) ∈ socComplementaritySet E) (u v : V) :
    u ∈ socProjectionLimitingCoderivative (x - y) v ↔
      WithLp.toLp 2 (u - v, -u) ∈ limitingNormalConeAt (socComplementarityPairs E)
        (WithLp.toLp 2 (x, y)) := by
  rw [socProjectionLimitingCoderivative, mem_limitingCoderivative_iff,
    (mem_socComplementaritySet_iff x y).mp hxy, ← image_socComplementarityPairs]
  change _ ∈ limitingNormalConeAt _ ((projectionGraphEquiv V) (WithLp.toLp 2 (x, y))) ↔ _
  rw [mem_limitingNormalConeAt_image_iff, projectionGraphEquiv_adjoint, sub_eq_add_neg]

/-- The tangent to the graph is itself the graph of the directional derivative. -/
theorem mem_posTangentConeAt_socProjectionGraph (z d w : V) :
    WithLp.toLp 2 (d, w) ∈ posTangentConeAt G (WithLp.toLp 2 (z, P z)) ↔
      socProjectionDirectionalDeriv z d = w := by
  let e := (WithLp.prodContinuousLinearEquiv 2 ℝ V V).symm.trans (projectionGraphEquiv V)
  have him : e '' socComplementaritySet E = G := by
    rw [← image_socComplementarityPairs, e.image_eq_preimage_symm,
      (projectionGraphEquiv V).image_eq_preimage_symm]
    rfl
  have hx : (P z, P z - z) ∈ socComplementaritySet E := by
    rw [mem_socComplementaritySet_iff, sub_sub_cancel]
  have ha (x y : V) : e (x, x - y) = WithLp.toLp 2 (y, x) :=
    WithLp.ofLp_injective 2 (Prod.ext (sub_sub_cancel x y) rfl)
  rw [← him, ← ha w d, ← ha (P z) z, mem_posTangentConeAt_image_iff e hx,
    mem_posTangentConeAt_socComplementaritySet_iff hx, sub_sub_cancel, sub_sub_cancel]

theorem mem_socProjectionRegularCoderivative_iff (z u v : V) :
    u ∈ socProjectionRegularCoderivative z v ↔
      ∀ d : V, ⟪u, d⟫ ≤ ⟪v, socProjectionDirectionalDeriv z d⟫ := by
  have hx : WithLp.toLp 2 (z, P z) ∈ G := rfl
  rw [socProjectionRegularCoderivative, mem_regularCoderivative_iff,
    regularNormalConeAt_eq_conePolar hx, SetLike.mem_coe, mem_conePolar]
  constructor
  · intro h d
    have hi := h _ ((mem_posTangentConeAt_socProjectionGraph z d _).mpr rfl)
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_left, ← sub_eq_add_neg,
      sub_nonpos] using hi
  · intro h p hp
    obtain ⟨⟨d, w⟩⟩ := p
    have he := (mem_posTangentConeAt_socProjectionGraph z d w).mp hp
    simpa only [WithLp.prod_inner_apply, WithLp.ofLp_toLp, inner_neg_left, ← sub_eq_add_neg,
      sub_nonpos, he] using h d

theorem mem_socProjectionLimitingCoderivative_iff (z u v : V) :
    u ∈ socProjectionLimitingCoderivative z v ↔ ∃ a b c : ℕ → V,
      Tendsto a atTop (𝓝 z) ∧ Tendsto b atTop (𝓝 u) ∧ Tendsto c atTop (𝓝 v) ∧
      ∀ n, b n ∈ socProjectionRegularCoderivative (a n) (c n) := by
  rw [socProjectionLimitingCoderivative, mem_limitingCoderivative_iff,
    mem_limitingNormalConeAt_iff, and_iff_right (show WithLp.toLp 2 (z, P z) ∈ G from rfl)]
  constructor
  · rintro ⟨p, q, hp, hq, hm⟩
    have ha := ((WithLp.prod_continuous_ofLp 2 V V).tendsto _).comp hp
    have hb := ((WithLp.prod_continuous_ofLp 2 V V).tendsto _).comp hq
    rw [WithLp.ofLp_toLp, nhds_prod_eq] at ha hb
    refine ⟨fun n => (p n).fst, fun n => (q n).fst, fun n => -(q n).snd, ha.fst, hb.fst, ?_, ?_⟩
    · have hv := hb.snd.neg
      rw [neg_neg] at hv
      exact hv
    · intro n
      have he : (p n).snd = P (p n).fst := (hm n).1
      rw [socProjectionRegularCoderivative, mem_regularCoderivative_iff, neg_neg, ← he]
      exact hm n
  · rintro ⟨a, b, c, ha, hb, hc, hm⟩
    have hp := ((lipschitzWith_coneProjection (secondOrderCone E)).continuous.tendsto z).comp ha
    exact ⟨fun n => WithLp.toLp 2 (a n, P (a n)), fun n => WithLp.toLp 2 (b n, -c n),
      ((WithLp.prod_continuous_toLp 2 V V).tendsto _).comp (ha.prodMk_nhds hp),
      ((WithLp.prod_continuous_toLp 2 V V).tendsto _).comp (hb.prodMk_nhds hc.neg), hm⟩

end

end Optimlib
