/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ProjectionSecondDerivative
public import Optimlib.Cone.SecondOrder.TangentCriterion

/-!
# Parabolic tangent criteria

The first-order tangent condition cancels the linear term in the parabolic quotient.
The second-order Hadamard limit then works along every positive step sequence.
-/

public section

open Filter Topology

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
local notation "V" => WithLp 2 (ℝ × E)
local notation "K" => (secondOrderCone E : Set V)
local notation "Ω" => socComplementaritySet E
local notation "P" => coneProjection (secondOrderCone E)

private theorem soc_second_criteria {x d : V} (hx : x ∈ K) (hd : d ∈ posTangentConeAt K x) (p : V) :
    (p ∈ secondOrderTangentSet K x d ↔ socProjectionSecondDirectionalDeriv x d p = p) ∧
    (p ∈ innerSecondOrderTangentSet K x d ↔ socProjectionSecondDirectionalDeriv x d p = p) := by
  have h := tendsto_socProjection_second_hadamard x d p
  simp only [coneProjection_soc_of_mem x hx, (mem_posTangentConeAt_soc_iff hx d).mp hd,
    ← sub_add_eq_sub_sub] at h
  exact secondOrderTangentSet_iff_of_retraction coneProjection_soc_mem coneProjection_soc_of_mem h

theorem mem_secondOrderTangentSet_soc_iff {x d : V} (hx : x ∈ K)
    (hd : d ∈ posTangentConeAt K x) (p : V) :
    p ∈ secondOrderTangentSet K x d ↔ socProjectionSecondDirectionalDeriv x d p = p :=
  (soc_second_criteria hx hd p).1

theorem innerSecondOrderTangentSet_soc_eq {x d : V} (hx : x ∈ K) (hd : d ∈ posTangentConeAt K x) :
    innerSecondOrderTangentSet K x d = secondOrderTangentSet K x d := by
  ext p
  exact (soc_second_criteria hx hd p).2.trans (soc_second_criteria hx hd p).1.symm

private theorem socComplementarity_second_criteria {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    ((p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p) ∧
    ((p, q) ∈ innerSecondOrderTangentSet Ω (x, y) (d, w) ↔
      socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p) := by
  have h := tendsto_socProjection_second_hadamard (x - y) (d - w) (p - q)
  simp only [(mem_socComplementaritySet_iff x y).mp hxy,
    (mem_posTangentConeAt_socComplementaritySet_iff hxy d w).mp hdw, ← sub_add_eq_sub_sub] at h
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 2 / 2 ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  have hl := tendsto_socComplementarityRetraction_scaled
    (a := fun t : ℝ => (x, y) + t • (d, w)) (s := fun t => t ^ 2 / 2)
    (p := p) (q := q) (b := socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q)) hs
    (by simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      add_sub_add_comm, ← smul_sub] using h)
  simpa only [socRetraction_coeff_eq] using secondOrderTangentSet_iff_of_retraction
    socComplementarityRetraction_mem socComplementarityRetraction_of_mem hl

/-- The projection test for second-order corrections to a complementary pair. -/
theorem mem_secondOrderTangentSet_socComplementaritySet_iff {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p :=
  (socComplementarity_second_criteria hxy hdw p q).1

/-- Inner and outer second-order tangent sets coincide in every feasible direction. -/
theorem innerSecondOrderTangentSet_socComplementaritySet_eq {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    innerSecondOrderTangentSet Ω (x, y) (d, w) = secondOrderTangentSet Ω (x, y) (d, w) := by
  ext ⟨p, q⟩
  exact (socComplementarity_second_criteria hxy hdw p q).2.trans
    (socComplementarity_second_criteria hxy hdw p q).1.symm

/-- The second set equality of Proposition 4.1, for rewriting whole sets. -/
theorem secondOrderTangentSet_socComplementaritySet_eq {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    secondOrderTangentSet Ω (x, y) (d, w) =
      {a : V × V | socProjectionSecondDirectionalDeriv (x - y) (d - w) (a.1 - a.2) = a.1} := by
  ext ⟨p, q⟩
  exact mem_secondOrderTangentSet_socComplementaritySet_iff hxy hdw p q

/-- Second-order directional differentiability of the SOC complementarity set,
in the sense of Chen, Ye, Zhang and Zhou (2019), Definition 2.2. -/
theorem socComplementaritySet_secondOrder_directionallyDifferentiable {x y d w : V}
    (hxy : (x, y) ∈ Ω) (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    innerTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) ∧
    innerSecondOrderTangentSet Ω (x,y) (d,w) = secondOrderTangentSet Ω (x,y) (d,w) :=
  ⟨innerTangentConeAt_socComplementaritySet_eq hxy,
    innerSecondOrderTangentSet_socComplementaritySet_eq hxy hdw⟩

end Optimlib
