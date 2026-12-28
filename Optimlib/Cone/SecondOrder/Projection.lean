/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.Complementarity
public import Optimlib.Cone.SecondOrder.Spectral

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace
open NormedSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "V" => WithLp 2 (ℝ × E)

/-- Positive part obtained by truncating the two spectral values at zero. -/
def socPosPart (x : V) : V := socSpectralMap (fun a => max a 0) x

/-- Nonnegative magnitudes of the negative spectral values, in the original frame. -/
def socNegPart (x : V) : V := socSpectralMap (fun a => max (-a) 0) x

theorem socSpectralMap_mem (f : ℝ → ℝ) (hf : ∀ a, 0 ≤ f a) (x : V) :
    socSpectralMap f x ∈ secondOrderCone E :=
  socSpectralMap_mem_secondOrderCone f x (hf _) (hf _)

theorem socPosPart_mem (x : V) : socPosPart x ∈ secondOrderCone E :=
  socSpectralMap_mem _ (fun _ => le_max_right _ _) x

theorem socNegPart_mem (x : V) : socNegPart x ∈ secondOrderCone E :=
  socSpectralMap_mem _ (fun _ => le_max_right _ _) x

theorem socPosPart_sub_socNegPart (x : V) : socPosPart x - socNegPart x = x := by
  unfold socPosPart socNegPart socSpectralMap
  rw [add_sub_add_comm, ← sub_smul, ← sub_smul, max_zero_sub_max_neg_zero_eq_self,
    max_zero_sub_max_neg_zero_eq_self]
  exact socSpectralMap_id x

theorem socNegPart_of_mem {x : V} (hx : x ∈ secondOrderCone E) : socNegPart x = 0 := by
  obtain ⟨h₁, h₂⟩ := (mem_secondOrderCone_iff_socLambda x).mp hx
  simp [socNegPart, socSpectralMap, max_eq_right (neg_nonpos.mpr h₁),
    max_eq_right (neg_nonpos.mpr h₂)]

theorem socPosPart_of_mem {x : V} (hx : x ∈ secondOrderCone E) : socPosPart x = x := by
  simpa only [socNegPart_of_mem hx, sub_zero] using socPosPart_sub_socNegPart x

theorem socPosPart_of_neg_mem {x : V} (hx : -x ∈ secondOrderCone E) : socPosPart x = 0 := by
  simp only [mem_secondOrderCone, WithLp.neg_snd, WithLp.neg_fst, norm_neg] at hx
  have h₁ : socLambdaMin x ≤ 0 := by
    unfold socLambdaMin
    linarith [norm_nonneg x.snd]
  have h₂ : socLambdaMax x ≤ 0 := by unfold socLambdaMax; linarith
  simp [socPosPart, socSpectralMap, max_eq_right h₁, max_eq_right h₂]

/-- In the region between the two cones only the larger spectral value survives. -/
theorem socPosPart_of_middle {x : V} (hl : -‖x.snd‖ < x.fst) (hu : x.fst < ‖x.snd‖) :
    socPosPart x = ((x.fst + ‖x.snd‖) / 2) • WithLp.toLp 2 (1, normalize x.snd) := by
  have hp : 0 ≤ x.fst + ‖x.snd‖ := by linarith
  dsimp only [socPosPart, socSpectralMap, socLambdaMin, socLambdaMax, socFrameMax]
  rw [max_eq_right (sub_nonpos.mpr hu.le), max_eq_left hp, zero_smul, zero_add, smul_smul,
    mul_one_div]

/-- The spectral parts have zero Jordan product, even on the scalar axis. -/
theorem socJordanProduct_pos_neg (x : V) : socJordanProduct (socPosPart x) (socNegPart x) = 0 := by
  by_cases h : ‖x.snd‖ ≤ x.fst
  · rw [socNegPart_of_mem ((mem_secondOrderCone x).mpr h)]
    simp [socJordanProduct]
  by_cases h' : x.fst ≤ -‖x.snd‖
  · have hn : -x ∈ secondOrderCone E := by simpa using (le_neg.mpr h')
    rw [socPosPart_of_neg_mem hn]
    simp [socJordanProduct]
  have hu : x.snd ≠ 0 := by intro he; rw [he, norm_zero] at h h'; linarith
  have h₁ : socLambdaMin x ≤ 0 := sub_nonpos.mpr (le_of_not_ge h)
  have h₂ : 0 ≤ socLambdaMax x := by unfold socLambdaMax; linarith
  simp only [socPosPart, socNegPart, socSpectralMap, max_eq_right h₁, max_eq_left h₂,
    max_eq_left (neg_nonneg.mpr h₁), max_eq_right (neg_nonpos.mpr h₂), zero_smul, zero_add,
    add_zero, socJordanProduct_smul_left, socJordanProduct_smul_right]
  rw [socJordanProduct_comm, socJordanProduct_socFrameMin_socFrameMax (norm_normalize hu),
    smul_zero, smul_zero]

theorem socPosPart_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (x : V) :
    socPosPart (c • x) = c • socPosPart x := by
  rcases hc.eq_or_lt with rfl | hc
  · rw [zero_smul, zero_smul, socPosPart_of_mem (secondOrderCone E).zero_mem]
  simp only [socPosPart, socSpectralMap, socLambdaMin, socLambdaMax, WithLp.smul_fst,
    WithLp.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos hc,
    normalize_smul_of_pos hc, ← mul_sub, ← mul_add, smul_add, smul_smul,
    mul_max_of_nonneg _ _ hc.le, mul_zero]

variable [CompleteSpace E]

/-- The spectral positive part is the metric projection, by SOC complementarity. -/
theorem coneProjection_secondOrderCone_eq_socPosPart (x : V) :
    coneProjection (secondOrderCone E) x = socPosPart x := by
  have ho := congrArg WithLp.fst (socJordanProduct_pos_neg x)
  rw [socJordanProduct_fst, WithLp.zero_fst] at ho
  simpa only [socPosPart_sub_socNegPart] using
    (secondOrderCone_projection_sub_eq_iff (socPosPart x) (socNegPart x)).mpr
      ⟨socPosPart_mem x, socNegPart_mem x, ho⟩

/-- Projecting `-x` gives the negative part in the spectral frame of `x`. -/
theorem coneProjection_secondOrderCone_neg_eq_socNegPart (x : V) :
    coneProjection (secondOrderCone E) (-x) = socNegPart x := by
  have ho := congrArg WithLp.fst (socJordanProduct_pos_neg x)
  rw [socJordanProduct_fst, WithLp.zero_fst, real_inner_comm] at ho
  have h := (secondOrderCone_projection_sub_eq_iff (socNegPart x) (socPosPart x)).mpr
    ⟨socNegPart_mem x, socPosPart_mem x, ho⟩
  rwa [← neg_sub, socPosPart_sub_socNegPart] at h

theorem coneProjection_secondOrderCone_smul {c : ℝ} (hc : 0 ≤ c) (x : V) :
    coneProjection (secondOrderCone E) (c • x) = c • coneProjection (secondOrderCone E) x := by
  rw [coneProjection_secondOrderCone_eq_socPosPart, coneProjection_secondOrderCone_eq_socPosPart,
    socPosPart_smul_of_nonneg hc]

end Optimlib
