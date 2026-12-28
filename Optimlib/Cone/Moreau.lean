/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Cone.Projection

public section

open scoped Pointwise RealInnerProductSpace

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The polar cone uses nonpositive inner products, unlike `ProperCone.innerDual`. -/
noncomputable def conePolar (s : Set H) : ProperCone ℝ H := ProperCone.innerDual (-s)

theorem mem_conePolar {s : Set H} {y : H} :
    y ∈ conePolar s ↔ ∀ x ∈ s, ⟪y, x⟫ ≤ 0 := by
  change y ∈ ProperCone.innerDual (-s) ↔ _
  rw [ProperCone.mem_innerDual, ← (Equiv.neg H).forall_congr_right]
  simp only [Equiv.neg_apply, Set.neg_mem_neg, inner_neg_left, neg_nonneg, real_inner_comm _ y]

/-- The polar of a set is the negative of its positive dual. -/
theorem conePolar_eq_neg_innerDual (s : Set H) :
    (conePolar s : Set H) = -(ProperCone.innerDual s : Set H) := by
  ext y
  rw [SetLike.mem_coe, mem_conePolar, Set.mem_neg, SetLike.mem_coe, ProperCone.mem_innerDual]
  simp only [inner_neg_right, neg_nonneg, real_inner_comm _ y]

variable (K : ProperCone ℝ H)

/-- The bipolar of a closed convex cone is the cone itself. -/
theorem conePolar_conePolar : conePolar (conePolar (K : Set H) : Set H) = K := by
  change ProperCone.innerDual (-(conePolar (K : Set H) : Set H)) = K
  rw [conePolar_eq_neg_innerDual, neg_neg, ProperCone.innerDual_innerDual]

/-- Any orthogonal decomposition `z = x - y` with `x` in the cone and `y` in its
positive dual must use the projections of `z` and `-z`, respectively. -/
theorem moreau_decomposition_unique {z x y : H} (hz : z = x - y) (hx : x ∈ K)
    (hy : y ∈ ProperCone.innerDual (K : Set H)) (hxy : ⟪x, y⟫ = 0) :
    coneProjection K z = x ∧ coneProjection (ProperCone.innerDual (K : Set H)) (-z) = y := by
  rw [hz, neg_sub, coneProjection_sub_eq_iff, coneProjection_sub_eq_iff,
    ProperCone.innerDual_innerDual, real_inner_comm x y]
  exact ⟨⟨hx, hy, hxy⟩, hy, hx, hxy⟩

/-- Moreau's decomposition with the positive dual: subtract the dual projection of `-z`.
The two projected vectors are orthogonal. -/
theorem moreau_decomposition (z : H) :
    z = coneProjection K z - coneProjection (ProperCone.innerDual (K : Set H)) (-z) ∧
      ⟪coneProjection K z, coneProjection (ProperCone.innerDual (K : Set H)) (-z)⟫ = 0 := by
  let x := coneProjection K z
  have hz : z = x - (x - z) := (sub_sub_cancel x z).symm
  obtain ⟨hx, hy, hxy⟩ := (coneProjection_sub_eq_iff K x (x - z)).mp (by rw [sub_sub_cancel])
  rw [(moreau_decomposition_unique K hz hx hy hxy).2]
  exact ⟨hz, hxy⟩

/-- The nonnegative orthant with the Euclidean norm. -/
noncomputable def nonnegOrthant (ι : Type*) [Fintype ι] : ProperCone ℝ (EuclideanSpace ℝ ι) :=
  (ProperCone.nonneg ℝ (ι → ℝ)).comap (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap

@[simp] theorem mem_nonnegOrthant {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    x ∈ nonnegOrthant ι ↔ ∀ i, 0 ≤ x i := .rfl

/-- The nonnegative orthant is self-dual for the Euclidean inner product. -/
theorem innerDual_nonnegOrthant (ι : Type*) [Fintype ι] :
    ProperCone.innerDual (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) = nonnegOrthant ι := by
  classical
  apply ProperCone.ext
  intro y
  rw [ProperCone.mem_innerDual, mem_nonnegOrthant]
  constructor
  · intro h i
    have hi : EuclideanSpace.single i 1 ∈ nonnegOrthant ι := by
      rw [mem_nonnegOrthant]
      intro j
      rw [EuclideanSpace.single, PiLp.single_apply]
      split <;> simp
    simpa [EuclideanSpace.inner_single_left] using h hi
  · intro hy x hx
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hy i) ((mem_nonnegOrthant x).mp hx i)

/-- Projection onto the nonnegative orthant takes the positive part of each coordinate. -/
theorem coneProjection_nonnegOrthant {ι : Type*} [Fintype ι] (z : EuclideanSpace ℝ ι) :
    coneProjection (nonnegOrthant ι) z = z⁺ := by
  have h : ⟪z⁺, z⁻⟫ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change ⟪(z i)⁺, (z i)⁻⟫ = 0
    rcases le_total (z i) 0 with hi | hi
    · rw [posPart_eq_zero.mpr hi, inner_zero_left]
    · rw [negPart_eq_zero.mpr hi, inner_zero_right]
  have hy : z⁻ ∈ ProperCone.innerDual (nonnegOrthant ι : Set (EuclideanSpace ℝ ι)) := by
    rw [innerDual_nonnegOrthant]
    exact negPart_nonneg z
  exact (moreau_decomposition_unique _ (posPart_sub_negPart z).symm (posPart_nonneg z) hy h).1

end Optimlib
