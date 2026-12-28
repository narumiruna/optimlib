/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Optimlib.Cone.SecondOrder.Basic

@[expose] public section

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The Jordan product for the second-order cone in scalar-first coordinates. -/
def socJordanProduct (x y : V) : V :=
  WithLp.toLp 2 (x.fst * y.fst + ⟪x.snd, y.snd⟫, x.fst • y.snd + y.fst • x.snd)

/-- The Jordan square for the second-order cone. -/
def socSquare (x : V) : V := socJordanProduct x x

/-- The identity element for `socJordanProduct`. -/
def socUnit (E : Type*) [Zero E] : WithLp 2 (ℝ × E) := WithLp.toLp 2 (1, 0)

@[simp] theorem socJordanProduct_fst (x y : V) : (socJordanProduct x y).fst = ⟪x, y⟫ := by
  simp [socJordanProduct, mul_comm]

@[simp] theorem socJordanProduct_snd (x y : V) :
    (socJordanProduct x y).snd = x.fst • y.snd + y.fst • x.snd := rfl

theorem socJordanProduct_comm (x y : V) : socJordanProduct x y = socJordanProduct y x := by
  simp [socJordanProduct, mul_comm, real_inner_comm x.snd, add_comm]

theorem socJordanProduct_add_left (x y z : V) :
    socJordanProduct (x + y) z = socJordanProduct x z + socJordanProduct y z := by
  apply WithLp.ofLp_injective 2
  simp [socJordanProduct, add_mul, inner_add_left, add_smul, smul_add, add_add_add_comm]

theorem socJordanProduct_add_right (x y z : V) :
    socJordanProduct x (y + z) = socJordanProduct x y + socJordanProduct x z := by
  rw [socJordanProduct_comm, socJordanProduct_add_left, socJordanProduct_comm y,
    socJordanProduct_comm z]

theorem socJordanProduct_smul_left (a : ℝ) (x y : V) :
    socJordanProduct (a • x) y = a • socJordanProduct x y := by
  apply WithLp.ofLp_injective 2
  simp [socJordanProduct, real_inner_smul_left, mul_add, mul_assoc, smul_add,
    mul_smul, smul_comm y.fst a]

theorem socJordanProduct_smul_right (a : ℝ) (x y : V) :
    socJordanProduct x (a • y) = a • socJordanProduct x y := by
  rw [socJordanProduct_comm, socJordanProduct_smul_left, socJordanProduct_comm y]

@[simp] theorem socJordanProduct_socUnit_left (x : V) :
    socJordanProduct (socUnit E) x = x := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext <;> simp [socJordanProduct, socUnit]

@[simp] theorem socJordanProduct_socUnit_right (x : V) :
    socJordanProduct x (socUnit E) = x := by
  rw [socJordanProduct_comm, socJordanProduct_socUnit_left]

@[simp] theorem socSquare_fst (x : V) : (socSquare x).fst = x.fst ^ 2 + ‖x.snd‖ ^ 2 := by
  simp [socSquare, socJordanProduct, pow_two]

@[simp] theorem socSquare_snd (x : V) : (socSquare x).snd = (2 * x.fst) • x.snd := by
  rw [socSquare, socJordanProduct_snd, two_mul, add_smul]

theorem socSquare_mem (x : V) : socSquare x ∈ secondOrderCone E := by
  rw [mem_secondOrderCone, socSquare_snd, socSquare_fst, norm_smul, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [sq_nonneg (|x.fst| - ‖x.snd‖), sq_abs x.fst]

theorem socSquare_add (x y : V) :
    socSquare (x + y) = socSquare x + socSquare y + (2 : ℝ) • socJordanProduct x y := by
  simp only [socSquare, socJordanProduct_add_left, socJordanProduct_add_right,
    socJordanProduct_comm y x, two_smul]
  abel

theorem socSquare_sub (x y : V) :
    socSquare (x - y) = socSquare x + socSquare y - (2 : ℝ) • socJordanProduct x y := by
  rw [sub_eq_add_neg, socSquare_add, ← neg_one_smul ℝ y]
  simp only [socSquare, socJordanProduct_smul_left, socJordanProduct_smul_right]
  simp only [neg_one_smul, neg_neg, smul_neg, sub_eq_add_neg]

/-- The Jordan identity, without assuming associativity. -/
theorem socJordanProduct_jordan_identity (x y : V) :
    socJordanProduct (socJordanProduct x y) (socSquare x) =
      socJordanProduct x (socJordanProduct y (socSquare x)) := by
  have h : socSquare x = (2 * x.fst) • x + (‖x.snd‖ ^ 2 - x.fst ^ 2) • socUnit E := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp [socUnit]
      ring
    · simp [socUnit]
  simp only [h, socJordanProduct_add_right, socJordanProduct_smul_right,
    socJordanProduct_socUnit_right, socJordanProduct_comm y x,
    socJordanProduct_comm (socJordanProduct x y) x]

end

end Optimlib
