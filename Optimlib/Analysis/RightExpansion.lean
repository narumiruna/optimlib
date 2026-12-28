/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-!
# Second-order expansions from the right

`HasRightExpansion f x d p` uses positive steps and the convention `t² / 2` for
its second-order term. It does not require `f 0 = x` or derivatives near zero.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace Optimlib

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First coefficient of the norm at a nonzero vector. -/
def radialFirst (u v : E) : ℝ := ⟪NormedSpace.normalize u, v⟫

/-- First coefficient of the unit direction at a nonzero vector. -/
def unitFirst (u v : E) : E :=
  ‖u‖⁻¹ • (v - radialFirst u v • NormedSpace.normalize u)

/-- Second coefficient of the norm at a nonzero vector. -/
def radialSecond (u v k : E) : ℝ :=
  ⟪NormedSpace.normalize u, k⟫ + ‖u‖ * ‖unitFirst u v‖ ^ 2

/-- Second coefficient of the unit direction at a nonzero vector. -/
def unitSecond (u v k : E) : E :=
  ‖u‖⁻¹ • (k - radialSecond u v k • NormedSpace.normalize u - (2 * radialFirst u v) • unitFirst u v)

/-- Remove the denominator in the radial first coefficient. -/
theorem norm_mul_radialFirst (u v : E) : ‖u‖ * radialFirst u v = ⟪u, v⟫ := by
  rw [radialFirst, ← real_inner_smul_left, NormedSpace.norm_smul_normalize]

/-- Express the radial second coefficient in terms of the original vectors. -/
theorem norm_mul_radialSecond {u : E} (hu : ‖u‖ ≠ 0) (v k : E) :
    ‖u‖ * radialSecond u v k = ⟪u, k⟫ + ‖v‖ ^ 2 - radialFirst u v ^ 2 := by
  have hn := NormedSpace.norm_normalize_eq_one_iff.mpr (norm_ne_zero_iff.mp hu)
  rw [radialSecond, mul_add, ← real_inner_smul_left, NormedSpace.norm_smul_normalize,
    unitFirst, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
    mul_pow, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (NormedSpace.normalize u) v,
    norm_smul, hn, Real.norm_eq_abs, mul_one, sq_abs, ← radialFirst]
  field_simp
  ring

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A second-order expansion `f t = x + t • d + (t² / 2) • p + o(t²)` as `t → 0⁺`. -/
def HasRightExpansion (f : ℝ → F) (x d p : F) : Prop :=
  Tendsto (fun t : ℝ => (t ^ 2 / 2)⁻¹ • (f t - x - t • d)) (𝓝[>] 0) (𝓝 p)

namespace HasRightExpansion

variable {f g : ℝ → F} {x a c y b e : F}

/-- An eventual equality for positive steps suffices to transfer an expansion. -/
theorem congr (hf : HasRightExpansion f x a c) (hfg : f =ᶠ[𝓝[>] 0] g) :
    HasRightExpansion g x a c := by
  apply Tendsto.congr' _ hf
  filter_upwards [hfg] with t ht
  rw [ht]

/-- The exact parabolic path has the specified coefficients. -/
theorem line (x a c : F) :
    HasRightExpansion (fun t : ℝ => x + t • a + (t ^ 2 / 2) • c) x a c := by
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [show x + t • a + (t ^ 2 / 2) • c - x - t • a = (t ^ 2 / 2) • c by abel,
    inv_smul_smul₀ (by positivity : t ^ 2 / 2 ≠ 0)]

theorem const (x : F) : HasRightExpansion (fun _ => x) x 0 0 := by
  simpa using line x 0 0

private theorem tendsto_step : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The first difference quotient recovers the first coefficient. -/
theorem tendsto_slope (hf : HasRightExpansion f x a c) :
    Tendsto (fun t : ℝ => t⁻¹ • (f t - x)) (𝓝[>] 0) (𝓝 a) := by
  unfold HasRightExpansion at hf
  have h := (tendsto_const_nhds (x := a)).add ((tendsto_step.div_const 2).smul hf)
  rw [zero_div, zero_smul, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_smul, show t / 2 * (t ^ 2 / 2)⁻¹ = t⁻¹ by field_simp,
    smul_sub, inv_smul_smul₀ ht.ne', add_sub_cancel]

/-- The path converges to the constant coefficient. -/
theorem tendsto (hf : HasRightExpansion f x a c) : Tendsto f (𝓝[>] 0) (𝓝 x) := by
  have h := (tendsto_const_nhds (x := x)).add (tendsto_step.smul hf.tendsto_slope)
  rw [zero_smul, add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [smul_inv_smul₀ ht.ne', add_sub_cancel]

theorem add (hf : HasRightExpansion f x a c) (hg : HasRightExpansion g y b e) :
    HasRightExpansion (fun t => f t + g t) (x + y) (a + b) (c + e) := by
  apply (Tendsto.add hf hg).congr
  intro t
  module

theorem sub (hf : HasRightExpansion f x a c) (hg : HasRightExpansion g y b e) :
    HasRightExpansion (fun t => f t - g t) (x - y) (a - b) (c - e) := by
  apply (Tendsto.sub hf hg).congr
  intro t
  module

theorem neg (hf : HasRightExpansion f x a c) : HasRightExpansion (fun t => -f t) (-x) (-a) (-c) := by
  simpa using (const (0 : F)).sub hf

theorem const_smul (hf : HasRightExpansion f x a c) (r : ℝ) :
    HasRightExpansion (fun t => r • f t) (r • x) (r • a) (r • c) := by
  apply (Tendsto.const_smul hf r).congr
  intro t
  module

section Bilinear

variable {G H : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The cross term is twice the product of the two first-order quotients. -/
theorem bilinear {g : ℝ → G} {y b e : G}
    (hf : HasRightExpansion f x a c) (hg : HasRightExpansion g y b e) (B : F →L[ℝ] G →L[ℝ] H) :
    HasRightExpansion (fun t => B (f t) (g t)) (B x y) (B a y + B x b)
      (B c y + (2 : ℝ) • B a b + B x e) := by
  have h₁ := (B.flip y).continuous.tendsto c |>.comp hf
  have h₂ := (B.continuous₂.tendsto (a, b)).comp (hf.tendsto_slope.prodMk_nhds hg.tendsto_slope)
  have h₃ := ((B x).continuous.tendsto e).comp hg
  apply ((h₁.add (h₂.const_smul (2 : ℝ))).add h₃).congr
  intro t
  simp only [Function.comp_apply, Function.uncurry_apply_pair, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.map_smul₂, ContinuousLinearMap.map_sub₂]
  simp only [map_smul, map_sub]
  rw [show (t ^ 2 / 2)⁻¹ = 2 * t⁻¹ * t⁻¹ by rw [inv_div, div_eq_mul_inv, ← inv_pow]; ring]
  module

end Bilinear

theorem smul {f : ℝ → ℝ} {x a c : ℝ} (hf : HasRightExpansion f x a c)
    (hg : HasRightExpansion g y b e) :
    HasRightExpansion (fun t => f t • g t) (x • y) (a • y + x • b)
      (c • y + (2 : ℝ) • (a • b) + x • e) :=
  hf.bilinear hg (ContinuousLinearMap.lsmul ℝ ℝ)

/-- The first nonzero coefficient determines the sign. If the first two vanish,
the second coefficient is clipped without any eventual sign assumption. -/
theorem max_zero {f : ℝ → ℝ} {x a c : ℝ} (hf : HasRightExpansion f x a c) :
    HasRightExpansion (fun t => max (f t) 0) (max x 0)
      (if 0 < x then a else if x < 0 then 0 else max a 0)
      (if 0 < x then c else if x < 0 then 0 else if 0 < a then c else if a < 0 then 0
       else max c 0) := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [max_eq_left hx.le, ite_eq_left hx, ite_eq_left hx]
    apply hf.congr
    filter_upwards [tendsto_const_nhds.eventually_lt hf.tendsto hx] with t ht
    exact (max_eq_left ht.le).symm
  · simp only [max_self, lt_self_iff_false, ite_false]
    rcases lt_trichotomy 0 a with ha | rfl | ha
    · rw [max_eq_left ha.le, ite_eq_left ha]
      apply hf.congr
      filter_upwards [self_mem_nhdsWithin,
        tendsto_const_nhds.eventually_lt hf.tendsto_slope ha] with t (ht : 0 < t) h
      rw [sub_zero, smul_eq_mul] at h
      exact (max_eq_left (pos_of_mul_pos_right h (inv_nonneg.mpr ht.le)).le).symm
    · simp only [max_self, lt_self_iff_false, ite_false]
      apply (Tendsto.max hf tendsto_const_nhds).congr
      intro t
      simp only [smul_eq_mul, mul_zero, sub_zero,
        mul_max_of_nonneg _ _ (by positivity : 0 ≤ (t ^ 2 / 2)⁻¹)]
    · rw [max_eq_right ha.le, ite_eq_right ha.not_gt, ite_eq_left ha]
      apply (const (0 : ℝ)).congr
      filter_upwards [self_mem_nhdsWithin,
        hf.tendsto_slope.eventually_lt tendsto_const_nhds ha] with t (ht : 0 < t) h
      rw [sub_zero, smul_eq_mul] at h
      exact (max_eq_right (neg_of_mul_neg_right h (inv_nonneg.mpr ht.le)).le).symm
  · simp only [max_eq_right hx.le, ite_eq_right hx.not_gt, ite_eq_left hx]
    apply (const (0 : ℝ)).congr
    filter_upwards [hf.tendsto.eventually_lt tendsto_const_nhds hx] with t ht
    exact (max_eq_right ht.le).symm

/-- Cancel a scalar factor with nonzero limit from the second-order remainder. -/
private theorem of_smul_sub {r : ℝ → ℝ} {s : ℝ} (hr : Tendsto r (𝓝[>] 0) (𝓝 s))
    (hs : s ≠ 0) (h : HasRightExpansion (fun t => r t • (f t - (x + t • a))) 0 0 (s • c)) :
    HasRightExpansion f x a c := by
  have h' := (hr.inv₀ hs).smul h
  rw [inv_smul_smul₀ hs] at h'
  apply h'.congr'
  filter_upwards [hr.eventually_ne hs] with t ht
  rw [smul_zero, sub_zero, sub_zero, smul_comm, inv_smul_smul₀ ht, sub_add_eq_sub_sub]

variable {f : ℝ → E} {u v k : E}

/-- Rationalize the difference between the norm and its affine approximation. -/
theorem norm (hf : HasRightExpansion f u v k) (hu : ‖u‖ ≠ 0) :
    HasRightExpansion (fun t => ‖f t‖) ‖u‖ (radialFirst u v) (radialSecond u v k) := by
  have hl : HasRightExpansion (fun t : ℝ => ‖u‖ + t • radialFirst u v) ‖u‖ (radialFirst u v) 0 := by
    simpa only [smul_zero, add_zero] using line ‖u‖ (radialFirst u v) 0
  apply of_smul_sub (hf.tendsto.norm.add hl.tendsto) (by positivity)
  have hsq : HasRightExpansion (fun t => ⟪f t, f t⟫) ⟪u, u⟫ (⟪v, u⟫ + ⟪u, v⟫)
      (⟪k, u⟫ + (2 : ℝ) • ⟪v, v⟫ + ⟪u, k⟫) := hf.bilinear hf (innerSL ℝ)
  have h := hsq.sub (hl.smul hl)
  simp only [real_inner_self_eq_norm_sq, smul_eq_mul, zero_mul,
    mul_zero, zero_add, add_zero, real_inner_comm u v, real_inner_comm u k] at h
  rw [show ‖u‖ ^ 2 - ‖u‖ * ‖u‖ = 0 by ring,
    show ⟪u, v⟫ + ⟪u, v⟫ - (radialFirst u v * ‖u‖ + ‖u‖ * radialFirst u v) = 0 by
      rw [mul_comm (radialFirst u v), norm_mul_radialFirst]; ring,
    show ⟪u, k⟫ + 2 * ‖v‖ ^ 2 + ⟪u, k⟫ - 2 * (radialFirst u v * radialFirst u v) =
        (‖u‖ + ‖u‖) • radialSecond u v k by
      rw [smul_eq_mul, add_mul, norm_mul_radialSecond hu]; ring] at h
  apply h.congr
  filter_upwards with t
  simp only [smul_eq_mul]
  ring

/-- Solve `‖f t‖ • normalize (f t) = f t` for the unit-direction expansion. -/
theorem normalize (hf : HasRightExpansion f u v k) (hu : ‖u‖ ≠ 0) :
    HasRightExpansion (fun t => NormedSpace.normalize (f t)) (NormedSpace.normalize u)
      (unitFirst u v) (unitSecond u v k) := by
  have hl : HasRightExpansion (fun t : ℝ => NormedSpace.normalize u + t • unitFirst u v)
      (NormedSpace.normalize u) (unitFirst u v) 0 := by
    simpa only [smul_zero, add_zero] using line (NormedSpace.normalize u) (unitFirst u v) 0
  apply of_smul_sub hf.tendsto.norm hu
  have h := hf.sub ((hf.norm hu).smul hl)
  rw [NormedSpace.norm_smul_normalize, sub_self,
    show v - (radialFirst u v • NormedSpace.normalize u + ‖u‖ • unitFirst u v) = 0 by
      rw [unitFirst, smul_inv_smul₀ hu, add_sub_cancel, sub_self],
    smul_zero, add_zero, smul_smul, ← sub_sub] at h
  rw [unitSecond, smul_inv_smul₀ hu]
  apply h.congr
  filter_upwards with t
  rw [smul_sub, NormedSpace.norm_smul_normalize]

end HasRightExpansion

end Optimlib
