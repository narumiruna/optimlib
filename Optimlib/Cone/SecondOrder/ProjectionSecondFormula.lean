/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.RightExpansion
public import Optimlib.Cone.SecondOrder.ProjectionDerivative
import Mathlib.Tactic.Module

/-!
# Formula for the parabolic second directional derivative of the SOC projection

The coefficients correspond to the path `z + h • d + (h^2/2) • p`, for positive `h`.
At a nonzero boundary point the first-order coefficient determines whether the
second-order coefficient must be truncated.
-/

@[expose] public section

noncomputable section

namespace Optimlib

open NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

/-- Second coefficient when only the larger spectral value survives. -/
def socProjectionSecondMixed (z d p : V) : V :=
  (p.fst + radialSecond z.snd d.snd p.snd) • socFrameMax (normalize z.snd) +
    WithLp.toLp 2 (0, (d.fst + radialFirst z.snd d.snd) • unitFirst z.snd d.snd +
      ((z.fst + ‖z.snd‖) / 2) • unitSecond z.snd d.snd p.snd)

/-- Parabolic second right directional derivative of the second-order cone projection. -/
def socProjectionSecondDirectionalDeriv (z d p : V) : V :=
  let r := ‖z.snd‖
  if r < z.fst then p
  else if z.fst < -r then 0
  else if r = 0 then socProjectionDirectionalDeriv d p
  else
    let n := normalize z.snd
    let β := radialFirst z.snd d.snd
    let γ := radialSecond z.snd d.snd p.snd
    if z.fst = r then
      if β < d.fst then p
      else if d.fst < β then socProjectionSecondMixed z d p
      else p + max (γ - p.fst) 0 • socFrameMin n
    else if z.fst = -r then
      if d.fst + β < 0 then 0
      else if 0 < d.fst + β then socProjectionSecondMixed z d p
      else max (p.fst + γ) 0 • socFrameMax n
    else socProjectionSecondMixed z d p

variable {z d p : WithLp 2 (ℝ × E)}

theorem socProjectionSecondDirectionalDeriv_of_interior (h : ‖z.snd‖ < z.fst) :
    socProjectionSecondDirectionalDeriv z d p = p := by
  simp [socProjectionSecondDirectionalDeriv, h]

theorem socProjectionSecondDirectionalDeriv_of_neg_interior (h : z.fst < -‖z.snd‖) :
    socProjectionSecondDirectionalDeriv z d p = 0 := by
  have ht : ¬ ‖z.snd‖ < z.fst := by linarith [norm_nonneg z.snd]
  simp [socProjectionSecondDirectionalDeriv, h, ht]

@[simp] theorem socProjectionSecondDirectionalDeriv_zero (d p : V) :
    socProjectionSecondDirectionalDeriv 0 d p = socProjectionDirectionalDeriv d p := by
  simp [socProjectionSecondDirectionalDeriv]

theorem socProjectionSecondDirectionalDeriv_zero_zero [CompleteSpace E] (p : V) :
    socProjectionSecondDirectionalDeriv 0 0 p = coneProjection (secondOrderCone E) p := by
  rw [socProjectionSecondDirectionalDeriv_zero, coneProjection_secondOrderCone_eq_socPosPart]
  simp [socProjectionDirectionalDeriv]

theorem socProjectionSecondDirectionalDeriv_of_middle
    (hl : -‖z.snd‖ < z.fst) (hu : z.fst < ‖z.snd‖) :
    socProjectionSecondDirectionalDeriv z d p = socProjectionSecondMixed z d p := by
  have hr : ‖z.snd‖ ≠ 0 := by linarith
  simp [socProjectionSecondDirectionalDeriv, hr, hl.not_gt, hu.not_gt, hl.ne', hu.ne]

section Boundary

variable (hz : z.fst = ‖z.snd‖) (hr : 0 < ‖z.snd‖)
include hz hr

theorem socProjectionSecondDirectionalDeriv_of_boundary_inward
    (hd : radialFirst z.snd d.snd < d.fst) :
    socProjectionSecondDirectionalDeriv z d p = p := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd, show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith]

theorem socProjectionSecondDirectionalDeriv_of_boundary_outward
    (hd : d.fst < radialFirst z.snd d.snd) :
    socProjectionSecondDirectionalDeriv z d p = socProjectionSecondMixed z d p := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd, hd.not_gt,
    show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith]

theorem socProjectionSecondDirectionalDeriv_of_boundary_tangent
    (hd : d.fst = radialFirst z.snd d.snd) :
    socProjectionSecondDirectionalDeriv z d p =
      p + max (radialSecond z.snd d.snd p.snd - p.fst) 0 • socFrameMin (normalize z.snd) := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd, show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith]

/-- At the positive boundary the mixed coefficient separates into the acceleration,
a normal correction and the first-order change of the frame. -/
theorem socProjectionSecondMixed_of_boundary :
    socProjectionSecondMixed z d p =
      p + (radialSecond z.snd d.snd p.snd - p.fst) • socFrameMin (normalize z.snd) +
        WithLp.toLp 2 (0, (d.fst - radialFirst z.snd d.snd) • unitFirst z.snd d.snd) := by
  rw [socProjectionSecondMixed, hz, add_self_div_two, unitSecond, smul_inv_smul₀ hr.ne']
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · simp [socFrameMax, socFrameMin]
    ring
  · simp [socFrameMax, socFrameMin]
    module

theorem socProjectionSecondDirectionalDeriv_of_boundary_tangent_le
    (hd : d.fst = radialFirst z.snd d.snd) (hp : radialSecond z.snd d.snd p.snd ≤ p.fst) :
    socProjectionSecondDirectionalDeriv z d p = p := by
  rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent hz hr hd,
    max_eq_right (sub_nonpos.mpr hp), zero_smul, add_zero]

theorem socProjectionSecondDirectionalDeriv_of_boundary_tangent_ge
    (hd : d.fst = radialFirst z.snd d.snd) (hp : p.fst ≤ radialSecond z.snd d.snd p.snd) :
    socProjectionSecondDirectionalDeriv z d p = socProjectionSecondMixed z d p := by
  rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent hz hr hd,
    max_eq_left (sub_nonneg.mpr hp), socProjectionSecondMixed_of_boundary hz hr, hd, sub_self,
    zero_smul]
  exact (add_zero _).symm

end Boundary

section NegBoundary

variable (hz : z.fst = -‖z.snd‖) (hr : 0 < ‖z.snd‖)
include hz hr

theorem socProjectionSecondDirectionalDeriv_of_neg_boundary_inward
    (hd : d.fst + radialFirst z.snd d.snd < 0) :
    socProjectionSecondDirectionalDeriv z d p = 0 := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd,
    show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith, show -‖z.snd‖ ≠ ‖z.snd‖ by linarith]

theorem socProjectionSecondDirectionalDeriv_of_neg_boundary_outward
    (hd : 0 < d.fst + radialFirst z.snd d.snd) :
    socProjectionSecondDirectionalDeriv z d p = socProjectionSecondMixed z d p := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd, hd.not_gt,
    show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith, show -‖z.snd‖ ≠ ‖z.snd‖ by linarith]

theorem socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent
    (hd : d.fst + radialFirst z.snd d.snd = 0) :
    socProjectionSecondDirectionalDeriv z d p =
      max (p.fst + radialSecond z.snd d.snd p.snd) 0 • socFrameMax (normalize z.snd) := by
  simp [socProjectionSecondDirectionalDeriv, hz, hr.ne', hd,
    show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith, show -‖z.snd‖ ≠ ‖z.snd‖ by linarith]

theorem socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent_le
    (hd : d.fst + radialFirst z.snd d.snd = 0) (hp : p.fst + radialSecond z.snd d.snd p.snd ≤ 0) :
    socProjectionSecondDirectionalDeriv z d p = 0 := by
  rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent hz hr hd,
    max_eq_right hp, zero_smul]

theorem socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent_ge
    (hd : d.fst + radialFirst z.snd d.snd = 0) (hp : 0 ≤ p.fst + radialSecond z.snd d.snd p.snd) :
    socProjectionSecondDirectionalDeriv z d p = socProjectionSecondMixed z d p := by
  rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent hz hr hd,
    max_eq_left hp, socProjectionSecondMixed, hz, neg_add_cancel, zero_div, hd, zero_smul,
    zero_smul, add_zero]
  exact (add_zero _).symm

end NegBoundary

end Optimlib
