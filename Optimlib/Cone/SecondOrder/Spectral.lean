/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.JordanProduct
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Module

/-!
# Spectral calculus for the second-order cone

The two spectral values are ordered. The frame follows the direction of the vector
coordinate, so the frame reverses when a scalar function reverses the order. On the
scalar axis the values coincide and the formula does not need a unit vector in `E`.
-/

@[expose] public section

noncomputable section

namespace Optimlib

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- The smaller spectral value. -/
def socLambdaMin (x : V) : ℝ := x.fst - ‖x.snd‖

/-- The larger spectral value. -/
def socLambdaMax (x : V) : ℝ := x.fst + ‖x.snd‖

/-- The frame element for the smaller value when `w` is a unit vector. -/
def socFrameMin (w : E) : V := (1 / 2 : ℝ) • WithLp.toLp 2 (1, -w)

/-- The frame element for the larger value when `w` is a unit vector. -/
def socFrameMax (w : E) : V := (1 / 2 : ℝ) • WithLp.toLp 2 (1, w)

/-- Apply a scalar function to both spectral values in the frame of `x`. -/
def socSpectralMap (f : ℝ → ℝ) (x : V) : V :=
  f (socLambdaMin x) • socFrameMin (normalize x.snd) +
  f (socLambdaMax x) • socFrameMax (normalize x.snd)

omit [InnerProductSpace ℝ E] in
theorem socLambdaMin_le_socLambdaMax (x : V) : socLambdaMin x ≤ socLambdaMax x :=
  (sub_le_self _ (norm_nonneg _)).trans (le_add_of_nonneg_right (norm_nonneg _))

theorem mem_secondOrderCone_iff_socLambda (x : V) :
    x ∈ secondOrderCone E ↔ 0 ≤ socLambdaMin x ∧ 0 ≤ socLambdaMax x := by
  rw [and_iff_left_of_imp (fun h => h.trans (socLambdaMin_le_socLambdaMax x))]
  rw [socLambdaMin, sub_nonneg, mem_secondOrderCone]

@[simp] theorem socFrameMin_neg (w : E) : socFrameMin (-w) = socFrameMax w := by
  simp [socFrameMin, socFrameMax]

@[simp] theorem socFrameMax_neg (w : E) : socFrameMax (-w) = socFrameMin w := rfl

theorem socFrameMax_mem_secondOrderCone {w : E} (hw : ‖w‖ = 1) :
    socFrameMax w ∈ secondOrderCone E := by
  norm_num [socFrameMax, norm_smul, hw]

theorem socFrameMin_mem_secondOrderCone {w : E} (hw : ‖w‖ = 1) :
    socFrameMin w ∈ secondOrderCone E :=
  socFrameMax_mem_secondOrderCone ((norm_neg w).trans hw)

theorem norm_socFrameMax_sq {w : E} (hw : ‖w‖ = 1) : ‖socFrameMax w‖ ^ 2 = 1 / 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  norm_num [socFrameMax, norm_smul, hw]

theorem norm_socFrameMin_sq {w : E} (hw : ‖w‖ = 1) : ‖socFrameMin w‖ ^ 2 = 1 / 2 :=
  norm_socFrameMax_sq ((norm_neg w).trans hw)

/-- Convert a linear combination in a fixed frame to scalar-first coordinates. -/
theorem socFrame_linear_combination (w : E) (a b : ℝ) :
    a • socFrameMin w + b • socFrameMax w =
      WithLp.toLp 2 ((a + b) / 2, ((b - a) / 2) • w) := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [socFrameMin, socFrameMax]
    ring
  · simp [socFrameMin, socFrameMax]
    module

theorem socFrameMin_add_socFrameMax (w : E) : socFrameMin w + socFrameMax w = socUnit E := by
  simpa [socUnit] using socFrame_linear_combination w 1 1

theorem socJordanProduct_socFrameMin_socFrameMax {w : E} (hw : ‖w‖ = 1) :
    socJordanProduct (socFrameMin w) (socFrameMax w) = 0 := by
  apply WithLp.ofLp_injective 2
  norm_num [socJordanProduct, socFrameMin, socFrameMax, norm_smul, hw]

theorem socSquare_socFrameMin {w : E} (hw : ‖w‖ = 1) :
    socSquare (socFrameMin w) = socFrameMin w := by
  have h := socJordanProduct_socUnit_right (socFrameMin w)
  rw [← socFrameMin_add_socFrameMax w, socJordanProduct_add_right,
    socJordanProduct_socFrameMin_socFrameMax hw, add_zero] at h
  exact h

theorem socSquare_socFrameMax {w : E} (hw : ‖w‖ = 1) :
    socSquare (socFrameMax w) = socFrameMax w := by
  simpa using socSquare_socFrameMin ((norm_neg w).trans hw)

/-- Equal weights give a point on the scalar axis, independently of the direction. -/
theorem socFrame_eq_weights (w : E) (t : ℝ) :
    t • socFrameMin w + t • socFrameMax w = WithLp.toLp 2 (t, (0 : E)) := by
  rw [socFrame_linear_combination, add_self_div_two, sub_self, zero_div, zero_smul]

theorem socSpectralMap_of_snd_eq_zero (f : ℝ → ℝ) (x : V) (hx : x.snd = 0) :
    socSpectralMap f x = WithLp.toLp 2 (f x.fst, (0 : E)) := by
  simp [socSpectralMap, socLambdaMin, socLambdaMax, hx, socFrame_eq_weights]

theorem socSpectralMap_mem_secondOrderCone (f : ℝ → ℝ) (x : V)
    (hmin : 0 ≤ f (socLambdaMin x)) (hmax : 0 ≤ f (socLambdaMax x)) :
    socSpectralMap f x ∈ secondOrderCone E := by
  by_cases hx : x.snd = 0
  · rw [socSpectralMap_of_snd_eq_zero f x hx]
    simpa [socLambdaMin, hx] using hmin
  · have hw := norm_normalize hx
    exact add_mem ((secondOrderCone E).smul_mem (socFrameMin_mem_secondOrderCone hw) hmin)
      ((secondOrderCone E).smul_mem (socFrameMax_mem_secondOrderCone hw) hmax)

theorem socSpectralMap_id (x : V) : socSpectralMap id x = x := by
  rw [socSpectralMap, socFrame_linear_combination]
  simp only [id, socLambdaMin, socLambdaMax]
  rw [show (x.fst - ‖x.snd‖ + (x.fst + ‖x.snd‖)) / 2 = x.fst by ring,
    show (x.fst + ‖x.snd‖ - (x.fst - ‖x.snd‖)) / 2 = ‖x.snd‖ by ring,
    norm_smul_normalize]
  rfl

/-- Spectral decomposition, including the repeated-value case. -/
theorem soc_spectral_decomposition (x : V) :
    x = socLambdaMin x • socFrameMin (normalize x.snd) +
        socLambdaMax x • socFrameMax (normalize x.snd) :=
  (socSpectralMap_id x).symm

private theorem socSpectralMap_frame_of_lt (f : ℝ → ℝ) {w : E} (hw : ‖w‖ = 1)
    {a b : ℝ} (hab : a < b) :
    socSpectralMap f (a • socFrameMin w + b • socFrameMax w) =
      f a • socFrameMin w + f b • socFrameMax w := by
  have h : 0 < (b - a) / 2 := half_pos (sub_pos.mpr hab)
  rw [socFrame_linear_combination, socSpectralMap]
  simp only [socLambdaMin, socLambdaMax, WithLp.toLp_fst, WithLp.toLp_snd, norm_smul,
    Real.norm_eq_abs, abs_of_pos h, hw, mul_one, normalize_smul_of_pos h,
    normalize_eq_self_of_norm_eq_one hw]
  rw [show (a + b) / 2 - (b - a) / 2 = a by ring,
      show (a + b) / 2 + (b - a) / 2 = b by ring]

/-- A fixed unit frame works even when its coefficients are equal or in reverse order. -/
theorem socSpectralMap_frame (f : ℝ → ℝ) {w : E} (hw : ‖w‖ = 1) (a b : ℝ) :
    socSpectralMap f (a • socFrameMin w + b • socFrameMax w) =
      f a • socFrameMin w + f b • socFrameMax w := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact socSpectralMap_frame_of_lt f hw hab
  · rw [socFrame_eq_weights, socFrame_eq_weights, socSpectralMap_of_snd_eq_zero _ _ rfl]
    rfl
  · simpa [add_comm] using socSpectralMap_frame_of_lt f ((norm_neg w).trans hw) hba

theorem socSpectralMap_comp (f g : ℝ → ℝ) (x : V) :
    socSpectralMap f (socSpectralMap g x) = socSpectralMap (f ∘ g) x := by
  by_cases hx : x.snd = 0
  · rw [socSpectralMap_of_snd_eq_zero g x hx, socSpectralMap_of_snd_eq_zero _ x hx,
      socSpectralMap_of_snd_eq_zero _ _ rfl]
    rfl
  · exact socSpectralMap_frame f (norm_normalize hx) _ _

/-- Squaring both spectral values computes the Jordan square. -/
theorem socSpectralMap_sq (x : V) : socSpectralMap (fun t => t ^ 2) x = socSquare x := by
  rw [socSpectralMap, socFrame_linear_combination, socLambdaMin, socLambdaMax]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp
    ring
  · simp only [WithLp.ofLp_snd, socSquare_snd]
    rw [show ((x.fst + ‖x.snd‖) ^ 2 - (x.fst - ‖x.snd‖) ^ 2) / 2 =
      2 * x.fst * ‖x.snd‖ by ring, mul_smul, norm_smul_normalize]

end Optimlib
