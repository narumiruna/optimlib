/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.TangentProduct
public import Optimlib.Cone.SecondOrder.SecondTangentCriterion

/-!
# Tangent sets of products of SOC complementarity sets

Each block is an ordinary pair of SOC points. The vector spaces can vary between blocks,
including blocks with a zero-dimensional vector part.
-/

public section

namespace Optimlib

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
  {x d : ∀ i, WithLp 2 (ℝ × E i) × WithLp 2 (ℝ × E i)}

local notation "Ω" => Set.univ.pi (fun i => socComplementaritySet (E i))

private theorem innerTangentConeAt_block_eq (hx : x ∈ Ω) (i : ι) :
    innerTangentConeAt (socComplementaritySet (E i)) (x i) =
      posTangentConeAt (socComplementaritySet (E i)) (x i) :=
  innerTangentConeAt_socComplementaritySet_eq (Set.mem_univ_pi.mp hx i)

variable [Fintype ι]

/-- The first-order tangent cone of a product of SOC complementarity sets splits by block. -/
theorem posTangentConeAt_pi_socComplementaritySet (hx : x ∈ Ω) :
    posTangentConeAt Ω x =
      Set.univ.pi fun i => posTangentConeAt (socComplementaritySet (E i)) (x i) :=
  posTangentConeAt_pi (innerTangentConeAt_block_eq hx)

/-- The product has the same inner and outer first-order tangent cones. -/
theorem innerTangentConeAt_pi_socComplementaritySet_eq (hx : x ∈ Ω) :
    innerTangentConeAt Ω x = posTangentConeAt Ω x :=
  innerTangentConeAt_pi_eq (innerTangentConeAt_block_eq hx)

private theorem innerSecondOrderTangentSet_block_eq (hx : x ∈ Ω)
    (hd : d ∈ posTangentConeAt Ω x) (i : ι) :
    innerSecondOrderTangentSet (socComplementaritySet (E i)) (x i) (d i) =
      secondOrderTangentSet (socComplementaritySet (E i)) (x i) (d i) := by
  rw [posTangentConeAt_pi_socComplementaritySet hx, Set.mem_univ_pi] at hd
  exact innerSecondOrderTangentSet_socComplementaritySet_eq (Set.mem_univ_pi.mp hx i) (hd i)

/-- The second-order tangent set in a tangent direction is the product of the block sets. -/
theorem secondOrderTangentSet_pi_socComplementaritySet (hx : x ∈ Ω)
    (hd : d ∈ posTangentConeAt Ω x) :
    secondOrderTangentSet Ω x d =
      Set.univ.pi fun i => secondOrderTangentSet (socComplementaritySet (E i)) (x i) (d i) :=
  secondOrderTangentSet_pi (innerSecondOrderTangentSet_block_eq hx hd)

/-- The product has the same inner and outer second-order tangent sets. -/
theorem innerSecondOrderTangentSet_pi_socComplementaritySet_eq (hx : x ∈ Ω)
    (hd : d ∈ posTangentConeAt Ω x) :
    innerSecondOrderTangentSet Ω x d = secondOrderTangentSet Ω x d :=
  innerSecondOrderTangentSet_pi_eq (innerSecondOrderTangentSet_block_eq hx hd)

/-- Chen, Ye, Zhang and Zhou (2019), Corollary 4.4: a finite product of SOC
complementarity sets is second-order directionally differentiable. -/
theorem pi_socComplementaritySet_secondOrder_directionallyDifferentiable (hx : x ∈ Ω)
    (hd : d ∈ posTangentConeAt Ω x) :
    innerTangentConeAt Ω x = posTangentConeAt Ω x ∧
    innerSecondOrderTangentSet Ω x d = secondOrderTangentSet Ω x d :=
  ⟨innerTangentConeAt_pi_socComplementaritySet_eq hx,
    innerSecondOrderTangentSet_pi_socComplementaritySet_eq hx hd⟩

end Optimlib
