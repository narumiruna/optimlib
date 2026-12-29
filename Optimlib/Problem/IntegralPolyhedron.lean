/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Convex.PolyhedralVertex

@[expose] public section

set_option autoImplicit false

namespace Optimlib.IntegerPolyhedron

open Matrix

variable {m n : Type*}

def ι (z : n → ℤ) : EuclideanSpace ℝ n := WithLp.toLp 2 (integerPoint z)

def Z (S : Set (EuclideanSpace ℝ n)) : Set (n → ℤ) := ι ⁻¹' S

def Integral (S : Set (EuclideanSpace ℝ n)) : Prop := S = convexHull ℝ (ι '' Z S)

@[simp] theorem ι_apply (z : n → ℤ) (i : n) : ι z i = z i := rfl

theorem mem_Z_iff {z : n → ℤ} {S : Set (EuclideanSpace ℝ n)} : z ∈ Z S ↔ ι z ∈ S := Iff.rfl

theorem mem_range_ι_iff {x : EuclideanSpace ℝ n} :
    x ∈ Set.range ι ↔ x.ofLp ∈ Set.range integerPoint := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, rfl⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, WithLp.ofLp_injective 2 hz⟩

theorem image_ι_Z (S : Set (EuclideanSpace ℝ n)) : ι '' Z S = S ∩ Set.range ι :=
  Set.image_preimage_eq_inter_range

theorem Integral.extremePoints_subset {S : Set (EuclideanSpace ℝ n)} (h : Integral S) :
    S.extremePoints ℝ ⊆ Set.range ι := by
  rw [show S = _ from h]
  exact extremePoints_convexHull_subset.trans (Set.image_subset_range _ _)

variable [Fintype n]

def P (A : Matrix m n ℤ) (b : m → ℤ) : Set (EuclideanSpace ℝ n) :=
  {x | 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint b}

theorem mem_P_iff {A : Matrix m n ℤ} {b : m → ℤ} {x : EuclideanSpace ℝ n} :
    x ∈ P A b ↔ 0 ≤ x ∧ A.map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤ integerPoint b := Iff.rfl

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

theorem P_eq_mulVec_le [DecidableEq n] (A : Matrix m n ℤ) (b : m → ℤ) :
    P A b = {x : EuclideanSpace ℝ n |
      (fromRows A (-1 : Matrix n n ℤ)).map (Int.castRingHom ℝ) *ᵥ x.ofLp ≤
        integerPoint (Sum.elim b 0)} := by
  ext x
  rw [mem_P_iff, Set.mem_ofPred_eq, fromRows_mulVec_le_integerPoint_iff,
    Matrix.map_neg _ (map_neg _), Matrix.map_one _ (map_zero _) (map_one _), neg_mulVec,
    one_mulVec, show integerPoint (0 : n → ℤ) = 0 by ext; simp [integerPoint], neg_nonpos]
  exact and_comm

theorem isPolyhedralSet_P [Fintype m] (A : Matrix m n ℤ) (b : m → ℤ) :
    IsPolyhedralSet (P A b) := by
  classical
  rw [P_eq_mulVec_le]
  exact isPolyhedralSet_mulVec_le _ _

end Optimlib.IntegerPolyhedron
