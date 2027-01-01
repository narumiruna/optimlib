module

public import Optimlib.Analysis.SchurPivot
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open Matrix Finset

noncomputable section

namespace Optimlib.SchurPivot

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "M" => Matrix ι ι ℝ

variable {Z K : Matrix ι ι ℝ} {J : Finset ι} {p : ι}

def update (Z K : M) (p : ι) : M :=
  K + (residual Z K p p)⁻¹ • vecMulVec ((graph Z K).col p) ((graph Z K).col p)

theorem graph_update (hz : Z.IsSymm) (hk : K.IsSymm) (p i j : ι) :
    graph Z (update Z K p) i j = graph Z K i j -
      graph Z K i p * (residual Z K p j / residual Z K p p) := by
  have h : (graph Z K).col p ᵥ* Z = (residual Z K).row p := by
    rw [← mulVec_transpose, hz.eq, ← col_mul_eq_mulVec_col]
    have hs : (residual Z K).IsSymm := by
      unfold Matrix.IsSymm residual graph
      rw [transpose_mul, transpose_sub, transpose_mul, hz.eq, hk.eq, transpose_one,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    exact funext fun k => hs.apply p k
  rw [update, graph, Matrix.add_mul, Matrix.smul_mul, vecMulVec_mul, h, ← sub_sub,
    Matrix.sub_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, col_apply,
    row_apply, div_eq_mul_inv]
  change graph Z K i j - _ = _
  ring

theorem residual_update (hz : Z.IsSymm) (hk : K.IsSymm) (p i j : ι) :
    residual Z (update Z K p) i j = residual Z K i j -
      residual Z K i p * (residual Z K p j / residual Z K p p) := by
  change (Z * graph Z (update Z K p)) i j = _
  simp only [Matrix.mul_apply, graph_update hz hk, mul_sub, sum_sub_distrib]
  simp only [residual, Matrix.mul_apply, sum_mul, mul_assoc]

namespace IsPartialInverse

theorem step (h : IsPartialInverse Z J K) (hz : Z.PosDef) (hp : p ∈ J) :
    IsPartialInverse Z (J.erase p) (update Z K p) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.IsSymm, update, transpose_add, transpose_smul, transpose_vecMulVec, h.symm.eq]
  · intro i hi j
    obtain ⟨hne, hi⟩ := mem_erase.mp hi
    simp [update, vecMulVec_apply, h.row i hi, h.graph_row hi, Matrix.one_apply_ne hne]
  · intro j hj i
    have he : graph Z (update Z K p) i j = 0 := by
      rw [graph_update hz.isHermitian.isSymm h.symm]
      by_cases hjp : j = p
      · subst j
        rw [div_self (h.residual_pos hz hp).ne', mul_one, sub_self]
      · have ho : j ∉ J := fun hh => hj (mem_erase.mpr ⟨hjp, hh⟩)
        rw [h.graph_outside j ho, h.residual_outside j ho, zero_div, mul_zero, sub_zero]
    exact (sub_eq_zero.mp he).symm

theorem residual_diag_step (h : IsPartialInverse Z J K) (hz : Z.PosDef)
    (p j : ι) :
    residual Z (update Z K p) j j =
      residual Z K j j - residual Z K p j ^ 2 / residual Z K p p := by
  rw [residual_update hz.isHermitian.isSymm h.symm,
    (h.residual_psd hz.posSemidef).isHermitian.isSymm.apply p j, sq, mul_div_assoc]

theorem residual_diag_le (h : IsPartialInverse Z J K) (hz : Z.PosDef)
    (hp : p ∈ J) (j : ι) : residual Z (update Z K p) j j ≤ residual Z K j j := by
  rw [h.residual_diag_step hz p]
  exact sub_le_self _ (div_nonneg (sq_nonneg _) (h.residual_pos hz hp).le)

theorem residual_sq_le (h : IsPartialInverse Z J K) (hz : Z.PosDef) (i j : ι) :
    residual Z K i j ^ 2 ≤ residual Z K j j * residual Z K i i := by
  by_cases hi : i ∈ J
  · have he := ((h.step hz hi).residual_psd hz.posSemidef).diag_nonneg (i := j)
    rw [h.residual_diag_step hz i] at he
    exact (div_le_iff₀ (h.residual_pos hz hi)).mp (sub_nonneg.mp he)
  · rw [(h.residual_psd hz.posSemidef).isHermitian.isSymm.apply j i,
      h.residual_outside i hi, h.residual_outside i hi]
    simp

theorem residual_abs_le (h : IsPartialInverse Z J K) (hz : Z.PosDef)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ i ∈ J, residual Z K i i ≤ r) (i j : ι) :
    |residual Z K i j| ≤ r := by
  have hdiag (k : ι) : residual Z K k k ≤ r := by
    by_cases hk : k ∈ J
    · exact hb k hk
    · rwa [h.residual_outside k hk]
  refine le_of_sq_le_sq ?_ hr
  rw [sq_abs, sq r]
  exact (h.residual_sq_le hz i j).trans
    (mul_le_mul (hdiag j) (hdiag i) (h.residual_psd hz.posSemidef).diag_nonneg hr)

theorem multiplier_le (h : IsPartialInverse Z J K) (hz : Z.PosDef) (hp : p ∈ J)
    (hmax : ∀ i ∈ J, residual Z K i i ≤ residual Z K p p) (j : ι) :
    |residual Z K p j / residual Z K p p| ≤ 1 := by
  have hpos := h.residual_pos hz hp
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos, one_mul]
  exact h.residual_abs_le hz hpos.le hmax _ _

end IsPartialInverse

end Optimlib.SchurPivot
