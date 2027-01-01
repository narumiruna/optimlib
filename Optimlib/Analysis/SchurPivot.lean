module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ

structure IsPartialInverse (Z : M) (J : Finset ι) (K : M) : Prop where
  symm : K.IsSymm
  row : ∀ i ∈ J, ∀ j, K i j = 0
  solve : ∀ j ∉ J, ∀ i, (K * Z) i j = (1 : M) i j

def graph (Z K : M) : M := 1 - K * Z

def residual (Z K : M) : M := Z * graph Z K

variable {Z K : Matrix ι ι ℝ} {J : Finset ι}

theorem initial (Z : M) : IsPartialInverse Z univ 0 := by
  exact ⟨by simp [Matrix.IsSymm], by simp, by simp⟩

namespace IsPartialInverse

theorem graph_outside (h : IsPartialInverse Z J K) : ∀ j ∉ J, ∀ i, graph Z K i j = 0 := by
  intro j hj i
  rw [graph, Matrix.sub_apply, h.solve j hj i, sub_self]

theorem graph_row (h : IsPartialInverse Z J K) {i : ι} (hi : i ∈ J) (j : ι) :
    graph Z K i j = (1 : M) i j := by
  simp [graph, Matrix.mul_apply, h.row i hi]

theorem graph_mul_eq_zero (h : IsPartialInverse Z J K) : graph Z K * K = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine sum_eq_zero fun k _ => ?_
  by_cases hk : k ∈ J
  · rw [h.row k hk, mul_zero]
  · rw [h.graph_outside k hk, zero_mul]

theorem mul_self (h : IsPartialInverse Z J K) : K * Z * K = K := by
  have he := h.graph_mul_eq_zero
  rwa [graph, Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, eq_comm] at he

theorem residual_eq (h : IsPartialInverse Z J K) (hz : Z.IsSymm) :
    residual Z K = (graph Z K)ᵀ * Z * graph Z K := by
  have hg : (graph Z K)ᵀ * Z = Z * graph Z K := by
    rw [graph, transpose_sub, transpose_one, transpose_mul, hz.eq, h.symm.eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have hgg : graph Z K * graph Z K = graph Z K := by
    change graph Z K * (1 - K * Z) = _
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, h.graph_mul_eq_zero,
      Matrix.zero_mul, sub_zero]
  rw [hg, residual, Matrix.mul_assoc, hgg]

theorem residual_psd (h : IsPartialInverse Z J K) (hz : Z.PosSemidef) :
    (residual Z K).PosSemidef := by
  rw [h.residual_eq hz.isHermitian.isSymm, ← conjTranspose_eq_transpose_of_trivial]
  exact hz.conjTranspose_mul_mul_same _

theorem residual_pos (h : IsPartialInverse Z J K) (hz : Z.PosDef)
    {i : ι} (hi : i ∈ J) : 0 < residual Z K i i := by
  have hn : (graph Z K).col i ≠ 0 := by
    intro he
    have he' := congrFun he i
    rw [col_apply, h.graph_row hi, Matrix.one_apply_eq, Pi.zero_apply] at he'
    exact one_ne_zero he'
  have hp := hz.dotProduct_mulVec_pos hn
  rw [star_trivial, ← col_mul_eq_mulVec_col] at hp
  rw [h.residual_eq hz.isHermitian.isSymm, Matrix.mul_assoc]
  exact hp

theorem residual_outside (h : IsPartialInverse Z J K) :
    ∀ j ∉ J, ∀ i, residual Z K i j = 0 := by
  intro j hj i
  simp [residual, Matrix.mul_apply, h.graph_outside j hj]

end IsPartialInverse

end Optimlib.SchurPivot
