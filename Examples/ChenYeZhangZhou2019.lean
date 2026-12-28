/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

/-!
# Tangent formulas for SOC complementarity sets

Chen, Ye, Zhang and Zhou (2019), [§§2–5](https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=4).
The scalar coordinate comes first. The paper writes `x̂ = (x₁,-x₂)` for `socReflect x`.
Steps tend to zero from above. The acceleration `(p,q)` has coefficient `h²/2`,
not `h²`. The case `n = 0` is a ray: there is no nonzero boundary vector to normalize.
-/

open scoped RealInnerProductSpace

namespace Optimlib.ChenYeZhangZhou2019

-- The ambient dimension m = n + 1 includes the scalar coordinate.
variable (n : ℕ)
local notation "V" => WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))

/-- The SOC complementarity set Ω on p. 2987. -/
noncomputable def complementaritySet : Set (V × V) :=
  let K := secondOrderCone (EuclideanSpace ℝ (Fin n))
  {p | p.1 ∈ K ∧ p.2 ∈ K ∧ ⟪p.1, p.2⟫ = 0}

/-- Chen, Ye, Zhang and Zhou (2019), *Exact formula for the second-order tangent set
of the second-order cone complementarity set*, p. 2988, equation (2).
https://math.ntnu.edu.tw/~jschen/Papers/CYZZ2019-SIOPT-2019.pdf#page=3 -/
theorem mem_complementaritySet_iff (x y : V) :
    (x, y) ∈ complementaritySet n ↔
      coneProjection (secondOrderCone (EuclideanSpace ℝ (Fin n))) (x - y) = x :=
  (secondOrderCone_projection_sub_eq_iff x y).symm

local notation "K" => (secondOrderCone (EuclideanSpace ℝ (Fin n)) : Set V)
local notation "Ω" => complementaritySet n

theorem complementaritySet_eq : Ω = socComplementaritySet (EuclideanSpace ℝ (Fin n)) := rfl

/-- Equation (3): the direction is a fixed point of the first-order projection test. -/
theorem mem_tangent_iff {x y : V} (hxy : (x, y) ∈ Ω) (d w : V) :
    (d, w) ∈ posTangentConeAt Ω (x, y) ↔ socProjectionDirectionalDeriv (x - y) (d - w) = d :=
  mem_posTangentConeAt_socComplementaritySet_iff hxy d w

/-- Equation (4), Proposition 4.1: accelerations use the same projection of differences. -/
theorem mem_secondOrderTangent_iff {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      socProjectionSecondDirectionalDeriv (x - y) (d - w) (p - q) = p :=
  mem_secondOrderTangentSet_socComplementaritySet_iff hxy hdw p q

/-- Theorem 4.3: both inner and outer constructions agree at each order. -/
theorem inner_eq_outer {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    innerTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) ∧
    innerSecondOrderTangentSet Ω (x, y) (d, w) = secondOrderTangentSet Ω (x, y) (d, w) :=
  socComplementaritySet_secondOrder_directionallyDifferentiable hxy hdw

/-- In the tangential cases of Theorem 4.5, `unitFirst` is the paper's angular velocity
`(d₂ - d₁ x̄₂) / x₁`. Here `x₁ = ‖x₂‖ > 0` and `x̄₂ = normalize x₂`. -/
theorem angular_velocity {x d : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) :
    unitFirst x.snd d.snd = x.fst⁻¹ • (d.snd - d.fst • NormedSpace.normalize x.snd) := by
  rw [socReflect_inner_radial hx, mul_eq_zero_iff_left hp.ne', sub_eq_zero] at hd
  rw [unitFirst, ← hx, hd]

/-- The two cross terms in case (iv), and in case (v) after swapping the pair. -/
theorem normal_acceleration {x d w : V} (hx : x.fst = ‖x.snd‖) (hp : 0 < x.fst)
    (hd : ⟪socReflect x, d⟫ = 0) (hw : ∃ c : ℝ, 0 < c ∧ w = c • socReflect x) (q : V) :
    (-q.fst) • NormedSpace.normalize x.snd - (2 * w.fst) • unitFirst x.snd d.snd =
      (-q.fst) • NormedSpace.normalize x.snd - (2 * w.fst / x.fst) • d.snd -
        (2 * d.fst / x.fst) • w.snd := by
  have he : w.snd = (-w.fst) • NormedSpace.normalize x.snd := by
    obtain ⟨c, _, rfl⟩ := hw
    simp [socReflect, hx, mul_smul, NormedSpace.norm_smul_normalize]
  rw [angular_velocity n hx hp hd, he, smul_smul, ← div_eq_mul_inv, smul_sub,
    smul_smul, smul_smul]
  rw [show 2 * d.fst / x.fst * -w.fst = -(2 * w.fst / x.fst * d.fst) by ring,
    neg_smul (2 * w.fst / x.fst * d.fst)]
  abel

/-- Theorem 4.5, pp. 2997–2998. Cases (iv) and (v) use the three alternatives of
`socBoundarySecondCondition`: inward, tangent with zero partner, or moving normal. -/
theorem secondOrder_cases {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) (p q : V) :
    (p, q) ∈ secondOrderTangentSet Ω (x, y) (d, w) ↔
      (‖x.snd‖ < x.fst ∧ y = 0 ∧ q = 0) ∨
      (x = 0 ∧ ‖y.snd‖ < y.fst ∧ p = 0) ∨
      (0 < x.fst ∧ 0 < y.fst ∧ p ∈ frontier (secondOrderTangentSet K x d) ∧
        q ∈ frontier (secondOrderTangentSet K y w) ∧
        (x.fst * w.fst - y.fst * d.fst) • (unitFirst y.snd w.snd - unitFirst x.snd d.snd) -
          p.fst • y.snd - q.fst • x.snd = x.fst • q.snd + y.fst • p.snd) ∨
      (x.fst = ‖x.snd‖ ∧ 0 < x.fst ∧ y = 0 ∧ socBoundarySecondCondition x d w p q) ∨
      (x = 0 ∧ y.fst = ‖y.snd‖ ∧ 0 < y.fst ∧ socBoundarySecondCondition y w d q p) ∨
      (x = 0 ∧ y = 0 ∧ (p, q) ∈ posTangentConeAt Ω (d, w)) :=
  mem_secondOrderTangentSet_socComplementaritySet_cases hxy hdw p q

open scoped Pointwise

/-- Corollary 4.4 (p. 2997): each inner set equals the outer product, with
the same positive step sequence for every block. -/
theorem product_tangents {ι : Type*} [Fintype ι] {x d : ι → V × V}
    (hx : x ∈ Set.univ.pi fun _ => Ω)
    (hd : d ∈ posTangentConeAt (Set.univ.pi fun _ => Ω) x) :
    let S := Set.univ.pi fun _ : ι => Ω
    innerTangentConeAt S x = posTangentConeAt S x ∧
    posTangentConeAt S x = (Set.univ.pi fun i => posTangentConeAt Ω (x i)) ∧
    innerSecondOrderTangentSet S x d = secondOrderTangentSet S x d ∧
    secondOrderTangentSet S x d = Set.univ.pi fun i => secondOrderTangentSet Ω (x i) (d i) := by
  let E := fun _ : ι => EuclideanSpace ℝ (Fin n)
  obtain ⟨h₁, h₂⟩ := pi_socComplementaritySet_secondOrder_directionallyDifferentiable
    (E := E) hx hd
  exact ⟨h₁, posTangentConeAt_pi_socComplementaritySet (E := E) hx, h₂,
    secondOrderTangentSet_pi_socComplementaritySet (E := E) hx hd⟩

/-- Proposition 5.1: the regular tangent is the greatest translation
subspace of the contingent cone, not its linear span. -/
theorem regular_tangent {x y : V} (hxy : (x, y) ∈ Ω) :
    ∃ L : Submodule ℝ (V × V), clarkeTangentConeAt Ω (x, y) = (L : Set (V × V)) ∧
      IsGreatest {W : Submodule ℝ (V × V) |
        posTangentConeAt Ω (x, y) + (W : Set (V × V)) ⊆ posTangentConeAt Ω (x, y)} L :=
  ⟨socTangentLinealitySubmodule hxy, clarkeTangentConeAt_socComplementaritySet hxy,
    isGreatest_socTangentLinealitySubmodule hxy⟩

/-- Corollary 5.2 and Proposition 5.3 (pp. 3003–3004): tangency is unchanged at
either order when a regular tangent is added. -/
theorem add_regular_tangent {x y d w : V} (hxy : (x, y) ∈ Ω)
    (hdw : (d, w) ∈ posTangentConeAt Ω (x, y)) :
    posTangentConeAt Ω (x, y) + clarkeTangentConeAt Ω (x, y) = posTangentConeAt Ω (x, y) ∧
    secondOrderTangentSet Ω (x, y) (d, w) + clarkeTangentConeAt Ω (x, y) =
      secondOrderTangentSet Ω (x, y) (d, w) := by
  rw [complementaritySet_eq, clarkeTangentConeAt_socComplementaritySet hxy]
  exact ⟨posTangentConeAt_socComplementaritySet_add_lineality hxy,
    secondOrderTangentSet_socComplementaritySet_add_lineality hxy hdw⟩

end Optimlib.ChenYeZhangZhou2019

#print axioms Optimlib.ChenYeZhangZhou2019.mem_complementaritySet_iff
