/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.PolyhedralVertex

/-!
# Integer points and integral polyhedra

We embed integer vectors in Euclidean space. Integrality means equality to the
convex hull of the embedded feasible vectors, without taking a closure.
-/

@[expose] public section

set_option autoImplicit false

namespace Optimlib.IntegerPolyhedron

open Matrix

variable {m n : Type*}

/-- Embed an integer vector in Euclidean space. -/
def ι (z : n → ℤ) : EuclideanSpace ℝ n := WithLp.toLp 2 (integerPoint z)

/-- The integer vectors whose images belong to `S`. -/
def Z (S : Set (EuclideanSpace ℝ n)) : Set (n → ℤ) := ι ⁻¹' S

/-- Every feasible point is a finite convex combination of feasible integer points,
and every such combination is feasible. -/
def Integral (S : Set (EuclideanSpace ℝ n)) : Prop := S = convexHull ℝ (ι '' Z S)

/-- The embedding acts by coordinatewise integer casts. -/
@[simp] theorem ι_apply (z : n → ℤ) (i : n) : ι z i = z i := rfl

/-- Feasibility of an integer vector is feasibility of its real image. -/
theorem mem_Z_iff {z : n → ℤ} {S : Set (EuclideanSpace ℝ n)} : z ∈ Z S ↔ ι z ∈ S := Iff.rfl

/-- Test integrality of a Euclidean point in ordinary coordinates. -/
theorem mem_range_ι_iff {x : EuclideanSpace ℝ n} :
    x ∈ Set.range ι ↔ x.ofLp ∈ Set.range integerPoint := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, WithLp.ofLp_injective 2 hz⟩

/-- The embedded feasible vectors form the integer part of `S`. -/
theorem image_ι_Z (S : Set (EuclideanSpace ℝ n)) : ι '' Z S = S ∩ Set.range ι :=
  Set.image_preimage_eq_inter_range

/-- Every extreme point of an integral set is an integer point, even without boundedness. -/
theorem Integral.extremePoints_subset {S : Set (EuclideanSpace ℝ n)} (h : Integral S) :
    S.extremePoints ℝ ⊆ Set.range ι := by
  rw [show S = _ from h]
  exact extremePoints_convexHull_subset.trans (Set.image_subset_range _ _)

variable [Fintype n]

/-- Nonnegative real solutions of `Ax ≤ b`, for integer data. -/
def P (A : Matrix m n ℤ) (b : m → ℤ) : Set (EuclideanSpace ℝ n) :=
  {x | 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint b}

/-- Membership in the continuous relaxation. -/
theorem mem_P_iff {A : Matrix m n ℤ} {b : m → ℤ} {x : EuclideanSpace ℝ n} :
    x ∈ P A b ↔ 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint b := Iff.rfl

/-- Stacking two blocks of integer rows enforces both systems. -/
theorem fromRows_mulVec_le_integerPoint_iff {p : Type*} (A : Matrix m n ℤ) (B : Matrix p n ℤ)
    (b : m → ℤ) (d : p → ℤ) (x : n → ℝ) :
    (fromRows A B).map (Int.castRingHom ℝ) *ᵥ x ≤ integerPoint (Sum.elim b d) ↔
      A.map (Int.castRingHom ℝ) *ᵥ x ≤ integerPoint b ∧
        B.map (Int.castRingHom ℝ) *ᵥ x ≤ integerPoint d := by
  rw [fromRows_map, fromRows_mulVec]
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨h₁, h₂⟩ (i | j)
    · exact h₁ i
    · exact h₂ j

/-- Append `-I` to express nonnegativity as ordinary inequality rows. -/
theorem P_eq_mulVec_le [DecidableEq n] (A : Matrix m n ℤ) (b : m → ℤ) :
    P A b = {x : EuclideanSpace ℝ n |
      (fromRows A (-1 : Matrix n n ℤ)).map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤
        integerPoint (Sum.elim b 0)} := by
  ext x
  rw [mem_P_iff, Set.mem_ofPred_eq, fromRows_mulVec_le_integerPoint_iff,
    Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _), neg_mulVec,
    one_mulVec, show integerPoint (0 : n → ℤ) = 0 by ext; simp [integerPoint], neg_nonpos]
  exact and_comm

/-- The nonnegative inequality formulation defines a polyhedron. -/
theorem isPolyhedralSet_P [Fintype m] (A : Matrix m n ℤ) (b : m → ℤ) :
    IsPolyhedralSet (P A b) := by
  classical
  rw [P_eq_mulVec_le]
  exact isPolyhedralSet_mulVec_le _ _

end Optimlib.IntegerPolyhedron
