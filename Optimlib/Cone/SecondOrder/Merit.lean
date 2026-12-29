/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.FischerBurmeister
public import Optimlib.Cone.SecondOrder.JordanStructure
public import Optimlib.Problem.Basic

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- Jordan multiplication by `x` is self-adjoint. -/
theorem socJordanProduct_inner_right (x y z : V) :
    ⟪socJordanProduct x y, z⟫ = ⟪y, socJordanProduct x z⟫ := by
  rw [socJordanProduct_comm x y, socJordanProduct_inner]

/-- The cone square root in the Fischer–Burmeister function. -/
def socFBRoot (x y : V) : V := socJordanSqrt (socSquare x + socSquare y)

theorem socFBRoot_mem (x y : V) : socFBRoot x y ∈ secondOrderCone E :=
  socJordanSqrt_mem _

theorem socSquare_socFBRoot (x y : V) :
    socSquare (socFBRoot x y) = socSquare x + socSquare y :=
  socSquare_socJordanSqrt (add_mem (socSquare_mem x) (socSquare_mem y))

theorem socFischerBurmeister_eq (x y : V) :
    socFischerBurmeister x y = socFBRoot x y - (x + y) := rfl

theorem socFBRoot_norm_sq (x y : V) : ‖socFBRoot x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [← socSquare_inner_socUnit, socSquare_socFBRoot, inner_add_left,
    socSquare_inner_socUnit, socSquare_inner_socUnit]

/-- The Fischer–Burmeister merit of Chen and Tseng (2005), equation (17). -/
def socFBMerit (x y : V) : ℝ := ‖socFischerBurmeister x y‖ ^ 2 / 2

theorem socFBMerit_nonneg (x y : V) : 0 ≤ socFBMerit x y := by
  unfold socFBMerit
  positivity

/-- The merit vanishes exactly at complementary pairs (Chen and Tseng, Proposition 1(a)). -/
theorem socFBMerit_eq_zero_iff (x y : V) :
    socFBMerit x y = 0 ↔ x ∈ secondOrderCone E ∧ y ∈ secondOrderCone E ∧ ⟪x, y⟫ = 0 := by
  simp [socFBMerit, socFischerBurmeister_eq_zero_iff]

variable {X : Type*}

private theorem mem_minimizers_univ_iff_eq_zero {f : X → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hzero : ∃ z, f z = 0) (z : X) : z ∈ minimizers f Set.univ ↔ f z = 0 := by
  obtain ⟨w, hw⟩ := hzero
  exact ⟨fun hz => le_antisymm ((hz.2 (Set.mem_univ w)).trans_eq hw) (hf z),
    fun hz => ⟨Set.mem_univ z, fun w _ => hz.le.trans (hf w)⟩⟩

/-- If the composed merit attains zero, its global minimizers solve the SOCCP and conversely. -/
theorem mem_minimizers_socFBMerit_iff (F G : X → V)
    (hzero : ∃ z, socFBMerit (F z) (G z) = 0) (z : X) :
    z ∈ minimizers (fun w => socFBMerit (F w) (G w)) Set.univ ↔
      (F z, G z) ∈ socComplementaritySet E := by
  rw [mem_minimizers_univ_iff_eq_zero (fun w => socFBMerit_nonneg (F w) (G w)) hzero]
  exact socFBMerit_eq_zero_iff _ _

variable {ι : Type*} [Fintype ι] {H : ι → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

theorem sum_socFBMerit_nonneg (x y : ∀ i, WithLp 2 (ℝ × H i)) :
    0 ≤ ∑ i, socFBMerit (x i) (y i) :=
  Finset.sum_nonneg fun _ _ => socFBMerit_nonneg _ _

/-- In the finite sum of equation (12), the blocks may have different dimensions. -/
theorem sum_socFBMerit_eq_zero_iff (x y : ∀ i, WithLp 2 (ℝ × H i)) :
    ∑ i, socFBMerit (x i) (y i) = 0 ↔ ∀ i, (x i, y i) ∈ socComplementaritySet (H i) := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => socFBMerit_nonneg (x i) (y i))]
  simp only [Finset.mem_univ, forall_true_left, socFBMerit_eq_zero_iff]
  rfl

/-- The unconstrained reformulation (15) for a solvable finite-block SOCCP. -/
theorem mem_minimizers_sum_socFBMerit_iff (F G : X → ∀ i, WithLp 2 (ℝ × H i))
    (hzero : ∃ z, ∑ i, socFBMerit (F z i) (G z i) = 0) (z : X) :
    z ∈ minimizers (fun w => ∑ i, socFBMerit (F w i) (G w i)) Set.univ ↔
      ∀ i, (F z i, G z i) ∈ socComplementaritySet (H i) := by
  rw [mem_minimizers_univ_iff_eq_zero (fun w => sum_socFBMerit_nonneg (F w) (G w)) hzero]
  exact sum_socFBMerit_eq_zero_iff _ _

end

end Optimlib
