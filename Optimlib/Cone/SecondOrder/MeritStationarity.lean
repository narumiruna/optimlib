/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Optimlib.Cone.SecondOrder.MeritPairing
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stationarity of the finite-block Fischer–Burmeister merit

Chen and Tseng (2005) write `∇F` and `∇G` for the transposes of the derivatives.
We impose (36) only at the point where we apply Proposition 3.
-/

@[expose] public section

set_option autoImplicit false

open scoped RealInnerProductSpace

namespace Optimlib

noncomputable section

section ColumnMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Column monotonicity of `A*` and `-B*` in (36), for derivatives `A` and `B`. -/
def ColumnMonotoneAdjoints (A B : H →L[ℝ] H) : Prop :=
  ∀ u v, A.adjoint u - B.adjoint v = 0 → 0 ≤ ⟪u, v⟫

private theorem ColumnMonotoneAdjoints.descent {A : H →L[ℝ] H} {B : H ≃L[ℝ] H}
    (h : ColumnMonotoneAdjoints A B) {u v : H} (huv : 0 < ⟪u, v⟫) :
    ⟪-B.symm u, A.adjoint u + B.toContinuousLinearMap.adjoint v⟫ < 0 := by
  let w := B.symm.toContinuousLinearMap.adjoint (A.adjoint u)
  have hw : A.adjoint u = B.toContinuousLinearMap.adjoint w := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left B.toContinuousLinearMap,
      ContinuousLinearMap.adjoint_inner_left B.symm.toContinuousLinearMap,
      ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, B.symm_apply_apply]
  rw [inner_neg_left, neg_lt_zero, hw, inner_add_right,
    B.toContinuousLinearMap.adjoint_inner_right, B.toContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearEquiv.coe_coe, B.apply_symm_apply]
  exact add_pos_of_nonneg_of_pos (h u w (sub_eq_zero.mpr hw)) huv

end ColumnMonotonicity

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)]

local notation "X" => PiLp 2 (fun i => WithLp 2 (ℝ × E i))

/-- The first partial gradient of the finite sum, assembled block by block. -/
def socFBGradXBlocks (x y : X) : X := WithLp.toLp 2 fun i => socFBGradX (x i) (y i)

/-- The second partial gradient of the finite sum, assembled block by block. -/
def socFBGradYBlocks (x y : X) : X := WithLp.toLp 2 fun i => socFBGradY (x i) (y i)

private theorem inner_socFBGradBlocks_nonneg (x y : X) :
    0 ≤ ⟪socFBGradXBlocks x y, socFBGradYBlocks x y⟫ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_nonneg fun i _ => inner_socFBGrad_nonneg (x i) (y i)

private theorem inner_socFBGradBlocks_eq_zero_iff (x y : X) :
    ⟪socFBGradXBlocks x y, socFBGradYBlocks x y⟫ = 0 ↔
      ∑ i, socFBMerit (x i) (y i) = 0 := by
  simp only [PiLp.inner_apply, socFBGradXBlocks, socFBGradYBlocks]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => inner_socFBGrad_nonneg (x i) (y i)),
    sum_socFBMerit_eq_zero_iff]
  simp only [Finset.mem_univ, forall_true_left, inner_socFBGrad_eq_zero_iff,
    socFischerBurmeister_eq_zero_iff]
  rfl

variable {F G : PiLp 2 (fun i => WithLp 2 (ℝ × E i)) → PiLp 2 (fun i => WithLp 2 (ℝ × E i))}
  {A B : PiLp 2 (fun i => WithLp 2 (ℝ × E i)) →L[ℝ] PiLp 2 (fun i => WithLp 2 (ℝ × E i))}
  {z : PiLp 2 (fun i => WithLp 2 (ℝ × E i))}

/-- Chain rule for (15). The derivatives may couple different blocks. -/
theorem hasGradientAt_sum_socFBMerit (hF : HasFDerivAt F A z) (hG : HasFDerivAt G B z) :
    HasGradientAt (fun w => ∑ i, socFBMerit (F w i) (G w i))
      (A.adjoint (socFBGradXBlocks (F z) (G z)) + B.adjoint (socFBGradYBlocks (F z) (G z))) z := by
  let P := fun i => PiLp.proj 2 (𝕜 := ℝ) (fun j => WithLp 2 (ℝ × E j)) i
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    (hasFDerivAt_socFBMerit (F z i) (G z i)).comp z
      (((P i).hasFDerivAt.comp z hF).prodMk ((P i).hasFDerivAt.comp z hG))
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h.congr_fderiv ?_
  ext d
  rw [sum_apply, InnerProductSpace.toDual_apply_apply, inner_add_left,
    A.adjoint_inner_left, B.adjoint_inner_left, PiLp.inner_apply, PiLp.inner_apply,
    ← Finset.sum_add_distrib]
  rfl

/-- Chen and Tseng, Proposition 3: under (36), stationary points are exactly zeros
of the composed merit. No invertibility assumption is needed. -/
theorem gradient_sum_socFBMerit_eq_zero_iff (hF : HasFDerivAt F A z) (hG : HasFDerivAt G B z)
    (h : ColumnMonotoneAdjoints A B) :
    gradient (fun w => ∑ i, socFBMerit (F w i) (G w i)) z = 0 ↔
      ∑ i, socFBMerit (F z i) (G z i) = 0 := by
  constructor
  · rw [(hasGradientAt_sum_socFBMerit hF hG).gradient]
    intro hg
    have hn := h (socFBGradXBlocks (F z) (G z)) (-socFBGradYBlocks (F z) (G z))
      (by rw [map_neg, sub_neg_eq_add, hg])
    rw [inner_neg_right, neg_nonneg] at hn
    exact (inner_socFBGradBlocks_eq_zero_iff _ _).mp
      (le_antisymm hn (inner_socFBGradBlocks_nonneg _ _))
  · intro hz
    have hmin : IsLocalMin (fun w => ∑ i, socFBMerit (F w i) (G w i)) z :=
      Filter.Eventually.of_forall fun w => hz.le.trans (sum_socFBMerit_nonneg (F w) (G w))
    rw [gradient, hmin.fderiv_eq_zero, map_zero]

/-- Chen and Tseng, Proposition 3: with invertible derivative `D` of `G`, the
paper's inverse transpose direction is `-D⁻¹` applied to the first partial gradient. -/
theorem inner_gradient_sum_socFBMerit_neg {D : X ≃L[ℝ] X}
    (hF : HasFDerivAt F A z) (hG : HasFDerivAt G (D : X →L[ℝ] X) z)
    (h : ColumnMonotoneAdjoints A D)
    (hg : gradient (fun w => ∑ i, socFBMerit (F w i) (G w i)) z ≠ 0) :
    ⟪-D.symm (socFBGradXBlocks (F z) (G z)),
      gradient (fun w => ∑ i, socFBMerit (F w i) (G w i)) z⟫ < 0 := by
  have hn := mt (gradient_sum_socFBMerit_eq_zero_iff hF hG h).mpr hg
  rw [(hasGradientAt_sum_socFBMerit hF hG).gradient]
  exact h.descent (lt_of_le_of_ne (inner_socFBGradBlocks_nonneg _ _)
    (Ne.symm (mt (inner_socFBGradBlocks_eq_zero_iff _ _).mp hn)))

end

end Optimlib
