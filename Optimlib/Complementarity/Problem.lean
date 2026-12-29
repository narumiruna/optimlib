/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.Moreau
public import Optimlib.Cone.Product
public import Optimlib.Cone.SecondOrder.Complementarity
public import Optimlib.Variational.Inequality

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def coneComplementaritySet (K : ProperCone ℝ H) : Set (H × H) :=
  {p | p.1 ∈ K ∧ p.2 ∈ ProperCone.innerDual (K : Set H) ∧ ⟪p.1, p.2⟫ = 0}

theorem mem_coneComplementaritySet_iff (K : ProperCone ℝ H) (x y : H) :
    (x, y) ∈ coneComplementaritySet K ↔
      x ∈ K ∧ y ∈ ProperCone.innerDual (K : Set H) ∧ ⟪x, y⟫ = 0 := Iff.rfl

theorem isVISolution_iff_mem_coneComplementaritySet (K : ProperCone ℝ H) (F : H → H) (x : H) :
    IsVISolution (K : Set H) F x ↔ (x, F x) ∈ coneComplementaritySet K := by
  rw [isVISolution_iff_coneProjection_eq K one_pos, one_smul, coneProjection_sub_eq_iff,
    mem_coneComplementaritySet_iff]

variable {ι : Type*} [Fintype ι]

theorem isVISolution_nonnegOrthant_iff (F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x : EuclideanSpace ℝ ι) :
    IsVISolution (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) F x ↔
      ∀ i, 0 ≤ x i ∧ 0 ≤ F x i ∧ x i * F x i = 0 := by
  rw [isVISolution_iff_mem_coneComplementaritySet, mem_coneComplementaritySet_iff,
    innerDual_nonnegOrthant, mem_nonnegOrthant, mem_nonnegOrthant, PiLp.inner_apply]
  simp only [Real.inner_apply, forall_and]
  refine and_congr_right fun hx => and_congr_right fun hy => ?_
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hx i) (hy i))]
  simp

theorem coneComplementaritySet_secondOrderCone (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] :
    coneComplementaritySet (secondOrderCone E) = socComplementaritySet E := by
  unfold coneComplementaritySet socComplementaritySet
  rw [innerDual_secondOrderCone]

theorem isVISolution_secondOrderCone_iff (F : WithLp 2 (ℝ × H) → WithLp 2 (ℝ × H))
    (x : WithLp 2 (ℝ × H)) :
    IsVISolution (secondOrderCone H : Set (WithLp 2 (ℝ × H))) F x ↔
      (x, F x) ∈ socComplementaritySet H := by
  rw [isVISolution_iff_mem_coneComplementaritySet, coneComplementaritySet_secondOrderCone]

variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)]

theorem mem_coneComplementaritySet_productCone_iff (K : ∀ i, ProperCone ℝ (E i))
    (x y : PiLp 2 E) :
    (x, y) ∈ coneComplementaritySet (productCone K) ↔
      ∀ i, (x i, y i) ∈ coneComplementaritySet (K i) := by
  simp_rw [mem_coneComplementaritySet_iff, ← coneProjection_sub_eq_iff]
  constructor
  · intro h i
    rw [← PiLp.sub_apply, ← coneProjection_productCone_apply, h]
  · intro h
    exact PiLp.ext fun i => by rw [coneProjection_productCone_apply, PiLp.sub_apply, h]

theorem isVISolution_product_secondOrderCone_iff
    (F : PiLp 2 (fun i => WithLp 2 (ℝ × E i)) → PiLp 2 (fun i => WithLp 2 (ℝ × E i)))
    (x : PiLp 2 (fun i => WithLp 2 (ℝ × E i))) :
    IsVISolution (productCone (fun i => secondOrderCone (E i)) : Set _) F x ↔
      ∀ i, (x i, F x i) ∈ socComplementaritySet (E i) := by
  rw [isVISolution_iff_mem_coneComplementaritySet, mem_coneComplementaritySet_productCone_iff]
  simp_rw [coneComplementaritySet_secondOrderCone]

variable {X Y : Type*}

def mpecFeasibleSet (F : X → Y × Y) (Ω : Set (Y × Y)) : Set X := F ⁻¹' Ω

theorem mpecFeasibleSet_graph_eq (K : ProperCone ℝ H) (F : H → H) :
    mpecFeasibleSet (fun x => (x, F x)) (coneComplementaritySet K) =
      {x | IsVISolution (K : Set H) F x} := by
  ext x
  exact (isVISolution_iff_mem_coneComplementaritySet K F x).symm

theorem mem_minimizers_mpecFeasibleSet_iff {f : X → ℝ} {F : X → Y × Y} {Ω : Set (Y × Y)}
    {x : X} :
    x ∈ minimizers f (mpecFeasibleSet F Ω) ↔ F x ∈ Ω ∧ ∀ y, F y ∈ Ω → f x ≤ f y := by
  rw [mem_minimizers_iff, isMinOn_iff]
  rfl

end Optimlib
