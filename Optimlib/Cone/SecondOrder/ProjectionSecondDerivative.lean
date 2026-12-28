/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Cone.SecondOrder.ProjectionSecondFormula
import Mathlib.Tactic.Module

/-!
# Parabolic second right derivative of the SOC projection

At the positive boundary, expand the correction to the identity from the smaller
spectral value. Below that boundary only the larger spectral value can contribute.
This leaves just one positive part to expand at either nonzero boundary.
-/

@[expose] public section

noncomputable section

open Filter Topology NormedSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "V" => WithLp 2 (ℝ × E)

private theorem expansion_frame {f : ℝ → ℝ} {x a c : ℝ} {g : ℝ → E} {n u v : E}
    (hf : HasRightExpansion f x a c) (hg : HasRightExpansion g n u v) :
    HasRightExpansion (fun t => f t • socFrameMax (g t)) (x • socFrameMax n)
      (a • socFrameMax n + WithLp.toLp 2 (0, (x / 2) • u))
      (c • socFrameMax n + WithLp.toLp 2 (0, a • u + (x / 2) • v)) := by
  have hw : HasRightExpansion (fun t => WithLp.toLp 2 ((1 : ℝ), g t))
      (WithLp.toLp 2 (1, n)) (WithLp.toLp 2 (0, u)) (WithLp.toLp 2 (0, v)) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
      (Tendsto.prodMk_nhds (HasRightExpansion.const (1 : ℝ)) hg)
  have h := hf.smul (hw.const_smul (1 / 2 : ℝ))
  have h₁ : x • (1 / 2 : ℝ) • WithLp.toLp 2 ((0 : ℝ), u) = WithLp.toLp 2 (0, (x / 2) • u) := by
    rw [smul_smul, mul_one_div]
    apply WithLp.ofLp_injective 2
    simp
  have h₂ : (2 : ℝ) • a • (1 / 2 : ℝ) • WithLp.toLp 2 ((0 : ℝ), u) +
      x • (1 / 2 : ℝ) • WithLp.toLp 2 ((0 : ℝ), v) = WithLp.toLp 2 (0, a • u + (x / 2) • v) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · simp
    · simp
      module
  rw [h₁, add_assoc (c • _), h₂] at h
  exact h

private theorem expansion_vertex [CompleteSpace E] (d p : V) :
    HasRightExpansion (fun t : ℝ => socPosPart (t • d + (t ^ 2 / 2) • p)) 0
      (socPosPart d) (socProjectionDirectionalDeriv d p) := by
  have hh : Tendsto (fun t : ℝ => t / 2) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using h.div_const 2
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact div_pos ht two_pos
  have h := (tendsto_socProjection_slope d p).comp hh
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  simp only [Function.comp_apply, coneProjection_secondOrderCone_eq_socPosPart, sub_zero]
  rw [show t ^ 2 / 2 = t * (t / 2) by ring, mul_smul, ← smul_add,
    socPosPart_smul_of_nonneg ht.le, ← smul_sub, smul_smul,
    show (t * (t / 2))⁻¹ * t = (t / 2)⁻¹ by field_simp]

private theorem socPosPart_eq_add_correction (x : V) (hx : 0 ≤ x.fst + ‖x.snd‖) :
    socPosPart x = x + max (‖x.snd‖ - x.fst) 0 • socFrameMin (normalize x.snd) := by
  have h := socPosPart_sub_socNegPart x
  rw [socNegPart, socSpectralMap, socLambdaMin, socLambdaMax, neg_sub,
    max_eq_right (neg_nonpos.mpr hx), zero_smul, add_zero] at h
  exact sub_eq_iff_eq_add.mp h

private theorem expansion_boundary (z d p : V) (hz : z.fst = ‖z.snd‖) (hr : 0 < ‖z.snd‖) :
    HasRightExpansion (fun t : ℝ => socPosPart (z + t • d + (t ^ 2 / 2) • p))
      (socPosPart z) (socProjectionDirectionalDeriv z d)
      (socProjectionSecondDirectionalDeriv z d p) := by
  have ht := HasRightExpansion.line z.fst d.fst p.fst
  have hu := HasRightExpansion.line z.snd d.snd p.snd
  have hw := expansion_frame (((hu.norm hr.ne').sub ht).max_zero) (hu.normalize hr.ne').neg
  have h := (HasRightExpansion.line z d p).add hw
  have hpos : 0 < z.fst + ‖z.snd‖ := by linarith
  have he := tendsto_const_nhds.eventually_lt (ht.tendsto.add hu.tendsto.norm) hpos
  have h' := h.congr (g := fun t : ℝ => socPosPart (z + t • d + (t ^ 2 / 2) • p)) (by
    filter_upwards [he] with t ht'
    exact (socPosPart_eq_add_correction _ ht'.le).symm)
  have hzero : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := rfl
  simp only [hz, sub_self, max_self, lt_self_iff_false, ite_false, zero_smul, zero_div,
    hzero, add_zero, socFrameMax_neg, sub_pos, sub_neg] at h'
  rw [socPosPart_of_mem ((mem_secondOrderCone z).mpr hz.ge)]
  have hd : socProjectionDirectionalDeriv z d =
      d + max (radialFirst z.snd d.snd - d.fst) 0 • socFrameMin (normalize z.snd) := by
    simp [socProjectionDirectionalDeriv, radialFirst, hz, hr.ne', show ¬ ‖z.snd‖ < -‖z.snd‖ by linarith]
  rw [hd]
  rcases lt_trichotomy d.fst (radialFirst z.snd d.snd) with hlt | heq | hgt
  · rw [socProjectionSecondDirectionalDeriv_of_boundary_outward hz hr hlt,
      socProjectionSecondMixed_of_boundary hz hr, max_eq_left (sub_nonneg.mpr hlt.le)]
    rw [ite_eq_left hlt, max_eq_left (sub_nonneg.mpr hlt.le), smul_neg, ← neg_smul,
      neg_sub, ← add_assoc] at h'
    exact h'
  · rw [socProjectionSecondDirectionalDeriv_of_boundary_tangent hz hr heq]
    simp only [heq, sub_self, max_self, lt_self_iff_false, ite_false, zero_smul, hzero,
      add_zero] at h' ⊢
    exact h'
  · rw [socProjectionSecondDirectionalDeriv_of_boundary_inward hz hr hgt]
    rw [ite_eq_right hgt.not_gt, ite_eq_left hgt, max_eq_right (sub_nonpos.mpr hgt.le)] at h'
    simpa only [max_eq_right (sub_nonpos.mpr hgt.le), zero_smul, hzero, add_zero] using h'

private theorem expansion_below (z d p : V) (hl : -‖z.snd‖ ≤ z.fst) (hu : z.fst < ‖z.snd‖) :
    HasRightExpansion (fun t : ℝ => socPosPart (z + t • d + (t ^ 2 / 2) • p))
      (socPosPart z) (socProjectionDirectionalDeriv z d)
      (socProjectionSecondDirectionalDeriv z d p) := by
  have hr : 0 < ‖z.snd‖ := by linarith
  have ht := HasRightExpansion.line z.fst d.fst p.fst
  have hv := HasRightExpansion.line z.snd d.snd p.snd
  have h := expansion_frame (ht.add (hv.norm hr.ne')).max_zero (hv.normalize hr.ne')
  have hval (x : V) (hx : x.fst < ‖x.snd‖) :
      socPosPart x = max (x.fst + ‖x.snd‖) 0 • socFrameMax (normalize x.snd) := by
    rw [socPosPart, socSpectralMap, socLambdaMin, max_eq_right (sub_nonpos.mpr hx.le),
      zero_smul, zero_add, socLambdaMax]
  have h' := h.congr (g := fun t : ℝ => socPosPart (z + t • d + (t ^ 2 / 2) • p)) (by
    filter_upwards [ht.tendsto.eventually_lt hv.tendsto.norm hu] with t ht'
    rw [hval _ (by simpa only [WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
      WithLp.smul_snd] using ht')]
    rfl)
  rw [hval z hu]
  simp only [socProjectionDirectionalDeriv, hu.not_gt, hl.not_gt, hr.ne', hu.ne, ite_false]
  rcases hl.eq_or_lt with he | hlt
  · have hzero : WithLp.toLp 2 ((0 : ℝ), (0 : E)) = 0 := rfl
    rw [ite_eq_left he.symm, ← radialFirst, ← he, neg_add_cancel, max_self, zero_smul]
    simp only [← he, neg_add_cancel, max_self, lt_self_iff_false, ite_false, zero_div,
      zero_smul, add_zero, hzero] at h'
    rcases lt_trichotomy (d.fst + radialFirst z.snd d.snd) 0 with hd | hd | hd
    · rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_inward he.symm hr hd]
      rw [ite_eq_right hd.not_gt, ite_eq_left hd, max_eq_right hd.le] at h'
      simpa only [max_eq_right hd.le, zero_smul, hzero, add_zero] using h'
    · rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_tangent he.symm hr hd]
      simp only [hd, max_self, lt_self_iff_false, ite_false, zero_smul, add_zero, hzero] at h'
      rw [hd, max_self, zero_smul]
      exact h'
    · rw [socProjectionSecondDirectionalDeriv_of_neg_boundary_outward he.symm hr hd,
        socProjectionSecondMixed, ← he, neg_add_cancel, zero_div, zero_smul, add_zero]
      rw [ite_eq_left hd, max_eq_left hd.le] at h'
      rw [max_eq_left hd.le]
      exact h'
  · have hp : 0 < z.fst + ‖z.snd‖ := neg_lt_iff_pos_add.mp hlt
    rw [ite_eq_right hlt.ne', socProjectionSecondDirectionalDeriv_of_middle hlt hu,
      max_eq_left hp.le]
    simp only [hp, ite_true, max_eq_left hp.le] at h'
    rw [show (z.fst + ‖z.snd‖) / (2 * ‖z.snd‖) = (z.fst + ‖z.snd‖) / 2 * ‖z.snd‖⁻¹ by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc], mul_smul]
    exact h'

variable [CompleteSpace E]

/-- Difference quotient for the parabolic right derivative with fixed acceleration. -/
theorem tendsto_socProjection_second (z d p : V) :
    Tendsto (fun t : ℝ => (t ^ 2 / 2)⁻¹ •
      (coneProjection (secondOrderCone E) (z + t • d + (t ^ 2 / 2) • p) -
        coneProjection (secondOrderCone E) z - t • socProjectionDirectionalDeriv z d))
      (𝓝[>] 0) (𝓝 (socProjectionSecondDirectionalDeriv z d p)) := by
  simp only [coneProjection_secondOrderCone_eq_socPosPart]
  change HasRightExpansion (fun t : ℝ => socPosPart (z + t • d + (t ^ 2 / 2) • p))
    (socPosPart z) (socProjectionDirectionalDeriv z d) (socProjectionSecondDirectionalDeriv z d p)
  have ht := (HasRightExpansion.line z.fst d.fst p.fst).tendsto
  have hr := (HasRightExpansion.line z.snd d.snd p.snd).tendsto.norm
  by_cases hp : ‖z.snd‖ < z.fst
  · rw [socProjectionSecondDirectionalDeriv_of_interior hp,
      socPosPart_of_mem ((mem_secondOrderCone z).mpr hp.le), socProjectionDirectionalDeriv,
      ite_eq_left hp]
    apply (HasRightExpansion.line z d p).congr
    filter_upwards [hr.eventually_lt ht hp] with t hh
    exact (socPosPart_of_mem ((mem_secondOrderCone _).mpr hh.le)).symm
  by_cases hn : z.fst < -‖z.snd‖
  · have hneg : -z ∈ secondOrderCone E := by simpa using (le_neg.mpr hn.le)
    rw [socProjectionSecondDirectionalDeriv_of_neg_interior hn, socPosPart_of_neg_mem hneg,
      socProjectionDirectionalDeriv, ite_eq_right hp, ite_eq_left hn]
    apply (HasRightExpansion.const (0 : V)).congr
    filter_upwards [hr.eventually_lt ht.neg (lt_neg.mpr hn)] with t hh
    symm
    apply socPosPart_of_neg_mem
    rw [mem_secondOrderCone, WithLp.neg_snd, norm_neg, WithLp.neg_fst]
    exact hh.le
  rcases (le_of_not_gt hp).eq_or_lt with he | hlt
  · rcases (norm_nonneg z.snd).eq_or_lt with hzero | hpos
    · have hz : z = 0 := by
        apply WithLp.ofLp_injective 2
        exact Prod.ext (he.trans hzero.symm) (norm_eq_zero.mp hzero.symm)
      rw [hz, socProjectionSecondDirectionalDeriv_zero, socPosPart_of_mem (secondOrderCone E).zero_mem]
      simpa [socProjectionDirectionalDeriv] using expansion_vertex d p
    exact expansion_boundary z d p he hpos
  exact expansion_below z d p (le_of_not_gt hn) hlt

/-- Parabolic Hadamard limit: the direction is fixed but the acceleration may vary as
the positive step tends to zero. -/
theorem tendsto_socProjection_second_hadamard (z d p : V) :
    Tendsto (fun u : ℝ × V => (u.1 ^ 2 / 2)⁻¹ •
      (coneProjection (secondOrderCone E) (z + u.1 • d + (u.1 ^ 2 / 2) • u.2) -
        coneProjection (secondOrderCone E) z - u.1 • socProjectionDirectionalDeriv z d))
      (𝓝[>] 0 ×ˢ 𝓝 p) (𝓝 (socProjectionSecondDirectionalDeriv z d p)) := by
  have hs : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 2 / 2 ≠ 0 := by
    filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  have h := tendsto_socProjection_second z d p
  simp only [← sub_add_eq_sub_sub] at h ⊢
  exact tendsto_coneProjection_scaled (secondOrderCone E)
    (u := fun t => z + t • d)
    (v := fun t => coneProjection (secondOrderCone E) z + t • socProjectionDirectionalDeriv z d)
    (s := fun t => t ^ 2 / 2) (d := p) hs h

end Optimlib
