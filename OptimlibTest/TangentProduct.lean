/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
import Optimlib

set_option autoImplicit false

namespace Optimlib.Examples

private theorem product_unit_interior (F : Type*) [NormedAddCommGroup F] :
    ‖(socUnit F).snd‖ < (socUnit F).fst := by simp [socUnit]

/-- With a single interior left point, a nonzero right component is forbidden at both orders. -/
theorem tangentProduct_single :
    let Ω := Set.univ.pi (fun _ : Fin 1 => socComplementaritySet ℝ)
    let x := fun _ : Fin 1 => (socUnit ℝ, (0 : WithLp 2 (ℝ × ℝ)))
    let y := fun _ : Fin 1 => ((0 : WithLp 2 (ℝ × ℝ)), socUnit ℝ)
    (-x) ∈ innerTangentConeAt Ω x ∧ y ∉ posTangentConeAt Ω x ∧
      -x ∈ innerSecondOrderTangentSet Ω x (-x) ∧ y ∉ secondOrderTangentSet Ω x (-x) := by
  intro Ω x y
  have hx : x ∈ Ω := by simp [Ω, x, socComplementaritySet, socUnit]
  have hd : -x ∈ posTangentConeAt Ω x := by
    rw [posTangentConeAt_pi_socComplementaritySet hx, Set.mem_univ_pi]
    intro i
    simp [x, mem_posTangentConeAt_socComplementaritySet_interior_left
      (product_unit_interior ℝ)]
  obtain ⟨h₁, h₂⟩ := pi_socComplementaritySet_secondOrder_directionallyDifferentiable hx hd
  rw [h₁, h₂, secondOrderTangentSet_pi_socComplementaritySet hx hd]
  refine ⟨hd, ?_⟩
  rw [posTangentConeAt_pi_socComplementaritySet hx]
  simp [x, y,
    mem_posTangentConeAt_socComplementaritySet_interior_left (product_unit_interior ℝ),
    mem_secondOrderTangentSet_socComplementaritySet_interior_left (product_unit_interior ℝ),
    show socUnit ℝ ≠ 0 by simp [socUnit, WithLp.ext_iff]]

section

local notation "Block" => fun i : Fin 2 => EuclideanSpace ℝ (Fin (i.val + 1))
local notation "PairAt" => fun i : Fin 2 => WithLp 2 (ℝ × Block i) × WithLp 2 (ℝ × Block i)

/-- The line and plane blocks have different active sides. A violation in the plane alone
excludes the whole direction and the whole correction. -/
theorem tangentProduct_two :
    let Ω := Set.univ.pi (fun i => socComplementaritySet (Block i))
    let x : ∀ i, PairAt i := fun i =>
      if i = 0 then (socUnit (Block i), 0) else (0, socUnit (Block i))
    let y : ∀ i, PairAt i := fun i => (socUnit (Block i), 0)
    x ∈ innerTangentConeAt Ω x ∧ y ∉ posTangentConeAt Ω x ∧
      -x ∈ innerSecondOrderTangentSet Ω x x ∧ y ∉ secondOrderTangentSet Ω x x := by
  intro Ω x y
  have hx : x ∈ Ω := by
    rw [Set.mem_univ_pi, Fin.forall_fin_two]
    simp [x, socComplementaritySet, socUnit]
  have hd : x ∈ posTangentConeAt Ω x := by
    rw [posTangentConeAt_pi_socComplementaritySet hx, Set.mem_univ_pi, Fin.forall_fin_two]
    simp [x, mem_posTangentConeAt_socComplementaritySet_interior_left (product_unit_interior _),
      mem_posTangentConeAt_socComplementaritySet_interior_right (product_unit_interior _)]
  rw [innerTangentConeAt_pi_socComplementaritySet_eq hx,
    innerSecondOrderTangentSet_pi_socComplementaritySet_eq hx hd,
    secondOrderTangentSet_pi_socComplementaritySet hx hd]
  refine ⟨hd, ?_⟩
  rw [posTangentConeAt_pi_socComplementaritySet hx]
  simp [x, y, Fin.forall_fin_two,
    mem_posTangentConeAt_socComplementaritySet_interior_left (product_unit_interior _),
    mem_posTangentConeAt_socComplementaritySet_interior_right (product_unit_interior _),
    mem_secondOrderTangentSet_socComplementaritySet_interior_left (product_unit_interior _),
    mem_secondOrderTangentSet_socComplementaritySet_interior_right (product_unit_interior _)]
  simp [socUnit, WithLp.ext_iff]

end

/-- A zero-dimensional vector part leaves scalar complementarity, not an empty block. -/
theorem tangentProduct_scalar :
    let E := EuclideanSpace ℝ (Fin 0)
    let Ω := Set.univ.pi (fun _ : Fin 2 => socComplementaritySet E)
    let e := socUnit E
    let u := ![(e, 0), (0, e)]
    let v := ![(e, 0), (e, e)]
    u ∈ innerTangentConeAt Ω 0 ∧ v ∉ posTangentConeAt Ω 0 ∧
      u ∈ innerSecondOrderTangentSet Ω 0 0 ∧ v ∉ secondOrderTangentSet Ω 0 0 := by
  intro E Ω e u v
  have hz : (0, 0) ∈ socComplementaritySet E := by simp [socComplementaritySet]
  have hx : 0 ∈ Ω := Set.mem_univ_pi.mpr fun _ => hz
  have hd : 0 ∈ posTangentConeAt Ω 0 := by
    rw [posTangentConeAt_pi_socComplementaritySet hx, Set.mem_univ_pi]
    exact fun _ => (mem_posTangentConeAt_socComplementaritySet_zero _ _).mpr hz
  obtain ⟨h₁, h₂⟩ := pi_socComplementaritySet_secondOrder_directionallyDifferentiable hx hd
  rw [h₁, h₂, secondOrderTangentSet_pi_socComplementaritySet hx hd,
    posTangentConeAt_pi_socComplementaritySet hx]
  simp [u, v, Fin.forall_fin_two,
    show (0 : WithLp 2 (ℝ × E) × WithLp 2 (ℝ × E)) = (0, 0) from rfl,
    mem_secondOrderTangentSet_socComplementaritySet_zero hz,
    mem_posTangentConeAt_socComplementaritySet_zero]
  simp [socComplementaritySet, e, socUnit, WithLp.prod_inner_apply]

end Optimlib.Examples

#print axioms Optimlib.innerTangentConeAt_pi
#print axioms Optimlib.posTangentConeAt_pi_subset
#print axioms Optimlib.posTangentConeAt_pi
#print axioms Optimlib.innerTangentConeAt_pi_eq
#print axioms Optimlib.innerSecondOrderTangentSet_pi
#print axioms Optimlib.secondOrderTangentSet_pi_subset
#print axioms Optimlib.secondOrderTangentSet_pi
#print axioms Optimlib.innerSecondOrderTangentSet_pi_eq
#print axioms Optimlib.posTangentConeAt_pi_socComplementaritySet
#print axioms Optimlib.innerTangentConeAt_pi_socComplementaritySet_eq
#print axioms Optimlib.secondOrderTangentSet_pi_socComplementaritySet
#print axioms Optimlib.innerSecondOrderTangentSet_pi_socComplementaritySet_eq
#print axioms Optimlib.pi_socComplementaritySet_secondOrder_directionallyDifferentiable
#print axioms Optimlib.Examples.tangentProduct_single
#print axioms Optimlib.Examples.tangentProduct_two
#print axioms Optimlib.Examples.tangentProduct_scalar
