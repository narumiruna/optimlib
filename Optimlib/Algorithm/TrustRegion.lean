/-
Copyright (c) 2026 なるみ
Released under the MIT license as described in the file LICENSE.
-/
module

public import Optimlib.Analysis.Descent
public import Optimlib.Analysis.QuadraticObjective
public import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Cauchy decrease and trust-region acceptance

The model change is `quadraticObjective B (-g)`. Only the quadratic form of `B`
occurs, so the ray calculation does not need symmetry. At a fixed nonstationary
point, the discrepancy between actual and predicted decrease is quadratic in the
radius, whereas any fixed fraction of the Cauchy bound is eventually linear.
-/

@[expose] public section

set_option autoImplicit false

open Filter Metric NormedSpace Set
open scoped NNReal RealInnerProductSpace Topology

namespace Optimlib

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {B : H →L[ℝ] H} {g : H} {M Δ : ℝ}

/-- Distance along the negative unit gradient. Only positive curvature gives
an unconstrained minimizer; otherwise the step reaches the boundary. -/
noncomputable def cauchyLength (slope curvature Δ : ℝ) : ℝ :=
  if 0 < curvature then min Δ (slope / curvature) else Δ

/-- The Cauchy step for gradient `g`, quadratic term `B` and radius `Δ`. -/
noncomputable def cauchyPoint (B : H →L[ℝ] H) (g : H) (Δ : ℝ) : H :=
  let u := normalize g; -(cauchyLength ‖g‖ ⟪B u, u⟫ Δ • u)

private theorem cauchyLength_spec {a : ℝ} (c : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    let r := cauchyLength a c Δ
    r ∈ Icc 0 Δ ∧ ∀ t ∈ Icc 0 Δ, c * r ^ 2 / 2 - a * r ≤ c * t ^ 2 / 2 - a * t := by
  have edge (h : c * Δ ≤ a) :
      ∀ t ∈ Icc 0 Δ, c * Δ ^ 2 / 2 - a * Δ ≤ c * t ^ 2 / 2 - a * t := by
    intro t ht
    have ht' : c * t ≤ a := by
      rcases le_total c 0 with hc | hc
      · exact (mul_nonpos_of_nonpos_of_nonneg hc ht.1).trans ha.le
      · exact (mul_le_mul_of_nonneg_left ht.2 hc).trans h
    have hf : 0 ≤ (Δ - t) * (2 * a - (c * Δ + c * t)) :=
      mul_nonneg (sub_nonneg.mpr ht.2) (by linarith only [h, ht'])
    linarith only [hf]
  dsimp only [cauchyLength]
  split_ifs with hc
  · rcases le_total Δ (a / c) with h | h
    · rw [min_eq_left h]
      exact ⟨⟨hΔ.le, le_rfl⟩, edge ((le_div_iff₀' hc).mp h)⟩
    · rw [min_eq_right h]
      refine ⟨⟨(div_pos ha hc).le, h⟩, fun t _ => ?_⟩
      have he := mul_div_cancel₀ a hc.ne'
      linarith only [mul_nonneg hc.le (sq_nonneg (t - a / c)),
        congrArg (· * t) he, congrArg (· * (a / c)) he]
  · exact ⟨⟨hΔ.le, le_rfl⟩,
      edge ((mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hc) hΔ.le).trans ha.le)⟩

private theorem model_on_gradient_ray (B : H →L[ℝ] H) (hg : g ≠ 0) (t : ℝ) :
    quadraticObjective B (-g) (-(t • normalize g)) =
      ⟪B (normalize g), normalize g⟫ * t ^ 2 / 2 - ‖g‖ * t := by
  have hu : ⟪g, normalize g⟫ = ‖g‖ := by
    calc
      _ = ⟪‖g‖ • normalize g, normalize g⟫ := by rw [norm_smul_normalize]
      _ = ‖g‖ := by rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_normalize hg]; ring
  rw [quadraticObjective, map_neg, map_smul, inner_neg_left, inner_neg_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hu]
  ring

/-- The Cauchy step minimizes the model on the truncated negative gradient ray. -/
theorem cauchyPoint_isMinOn (B : H →L[ℝ] H) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    IsMinOn (quadraticObjective B (-g)) ((fun t : ℝ => -(t • normalize g)) '' Icc 0 Δ)
      (cauchyPoint B g Δ) := by
  rw [isMinOn_iff]
  rintro _ ⟨t, ht, rfl⟩
  unfold cauchyPoint
  rw [model_on_gradient_ray B hg, model_on_gradient_ray B hg]
  exact (cauchyLength_spec _ (norm_pos_iff.mpr hg) hΔ).2 t ht

/-- Nonpositive curvature in the gradient direction gives a boundary step. -/
theorem norm_cauchyPoint_of_nonpos (hg : g ≠ 0) (hΔ : 0 < Δ)
    (hc : ⟪B (normalize g), normalize g⟫ ≤ 0) : ‖cauchyPoint B g Δ‖ = Δ := by
  simp [cauchyPoint, cauchyLength, not_lt.mpr hc, norm_smul, norm_normalize hg,
    Real.norm_of_nonneg hΔ.le]

private theorem abs_model_curvature_le (hB : ‖B‖ ≤ M) (p : H) :
    |⟪B p, p⟫| ≤ M * ‖p‖ ^ 2 := by
  rw [sq, ← mul_assoc]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((B.le_opNorm p).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))) (norm_nonneg _))

/-- Feasibility and predicted decrease, by comparison with the trial length
`min Δ (‖g‖ / M)` rather than an inverse of `B`. -/
theorem cauchy_decrease (hB : ‖B‖ ≤ M) (hM : 0 < M) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ‖cauchyPoint B g Δ‖ ≤ Δ ∧
      ‖g‖ * min Δ (‖g‖ / M) / 2 ≤ -quadraticObjective B (-g) (cauchyPoint B g Δ) := by
  have hnorm := norm_pos_iff.mpr hg
  constructor
  · have hr := (cauchyLength_spec ⟪B (normalize g), normalize g⟫ hnorm hΔ).1
    dsimp only [cauchyPoint]
    rw [norm_neg, norm_smul, Real.norm_of_nonneg hr.1, norm_normalize hg, mul_one]
    exact hr.2
  · let t := min Δ (‖g‖ / M)
    have ht : 0 < t := lt_min hΔ (div_pos hnorm hM)
    have hc : ⟪B (normalize g), normalize g⟫ ≤ M := by
      simpa [norm_normalize hg] using (abs_le.mp (abs_model_curvature_le hB (normalize g))).2
    have hct := (mul_le_mul_of_nonneg_right hc ht.le).trans
      ((le_div_iff₀' hM).mp (min_le_right Δ (‖g‖ / M)))
    have hq := isMinOn_iff.mp (cauchyPoint_isMinOn B hg hΔ) _
      ⟨t, ⟨ht.le, min_le_left _ _⟩, rfl⟩
    rw [model_on_gradient_ray B hg] at hq
    change ‖g‖ * t / 2 ≤ _
    linarith only [hq, mul_le_mul_of_nonneg_right hct ht.le]

/-- A ratio test is valid only for a strictly positive prediction. -/
def TrustRegionAccepts (actual predicted η : ℝ) : Prop :=
  0 < predicted ∧ η ≤ actual / predicted

/-- Acceptance at a positive threshold implies strict decrease of the objective. -/
theorem TrustRegionAccepts.decrease {actual predicted η : ℝ}
    (h : TrustRegionAccepts actual predicted η) (hη : 0 < η) : 0 < actual :=
  (mul_pos hη h.1).trans_le ((le_div_iff₀ h.1).mp h.2)

variable [CompleteSpace H] {f : H → ℝ} {x p : H} {L : ℝ≥0}

/-- The absolute difference between the actual and predicted decreases.
The derivative assumptions only concern the trial segment. -/
theorem trustRegion_model_error (hB : ‖B‖ ≤ M)
    (hd : ∀ z ∈ segment ℝ x (x + p), DifferentiableAt ℝ f z)
    (hL : LipschitzOnWith L (gradient f) (segment ℝ x (x + p))) :
    |f x - f (x + p) + quadraticObjective B (-gradient f x) p| ≤
      ((L : ℝ) + M) / 2 * ‖p‖ ^ 2 := by
  have hg : gradient (-f) = -gradient f := by
    funext z
    rw [gradient, fderiv_neg, map_neg]
    rfl
  have hupper := descent_lemma hd hL
  have hlower := descent_lemma (fun z hz => (hd z hz).neg) (by rw [hg]; exact hL.neg :
    LipschitzOnWith L (gradient (-f)) (segment ℝ x (x + p)))
  rw [add_sub_cancel_left] at hupper
  rw [hg, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, inner_neg_left, add_sub_cancel_left] at hlower
  obtain ⟨h₁, h₂⟩ := abs_le.mp (abs_model_curvature_le hB p)
  rw [quadraticObjective, inner_neg_left, abs_le]
  constructor <;> linarith only [h₁, h₂, hupper, hlower]

/-- At a fixed nonstationary point, all sufficiently small geometric radii
accept every feasible trial attaining a fixed positive fraction of the Cauchy
bound. The fraction may in particular be any `κ ∈ (0, 1]`. -/
theorem eventually_accept_trustRegion {s : Set H} {κ η β : ℝ} (hs : s ∈ 𝓝 x)
    (hd : ∀ z ∈ s, DifferentiableAt ℝ f z) (hL : LipschitzOnWith L (gradient f) s)
    (hg : gradient f x ≠ 0) (hB : ‖B‖ ≤ M) (hM : 0 < M) (hκ : 0 < κ)
    (hη : 0 < η) (hη' : η < 1) (hΔ : 0 < Δ) (hβ : 0 < β) (hβ' : β < 1) :
    ∀ᶠ n : ℕ in atTop, let δ := Δ * β ^ n
      ∀ p : H, ‖p‖ ≤ δ → κ * (‖gradient f x‖ * min δ (‖gradient f x‖ / M) / 2) ≤
        -quadraticObjective B (-gradient f x) p →
        TrustRegionAccepts (f x - f (x + p)) (-quadraticObjective B (-gradient f x) p) η ∧
          f (x + p) < f x := by
  obtain ⟨r, hr, hr'⟩ := nhds_basis_closedBall.mem_iff.mp hs
  let a := ((L : ℝ) + M) / 2
  let c := κ * ‖gradient f x‖ / 2
  have ha : 0 < a := by unfold a; positivity
  have hnorm := norm_pos_iff.mpr hg
  have hc : 0 < c := by unfold c; positivity
  have hlim : Tendsto (fun n : ℕ => Δ * β ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hβ.le hβ').const_mul Δ
  have hlim' : Tendsto (fun n : ℕ => a * (Δ * β ^ n)) atTop (𝓝 0) := by
    simpa using hlim.const_mul a
  filter_upwards [hlim.eventually_lt_const hr, hlim.eventually_lt_const (div_pos hnorm hM),
    hlim'.eventually_lt_const (mul_pos (sub_pos.mpr hη') hc)] with n hrn hmn hcn
  intro δ p hp hq
  have hδ : 0 < δ := mul_pos hΔ (pow_pos hβ n)
  have hpred : c * δ ≤ -quadraticObjective B (-gradient f x) p := by
    rw [min_eq_left (show δ ≤ ‖gradient f x‖ / M from hmn.le)] at hq
    unfold c δ
    linarith only [hq]
  have hpos := (mul_pos hc hδ).trans_le hpred
  have hseg : segment ℝ x (x + p) ⊆ s := by
    refine Subset.trans ((convex_closedBall x r).segment_subset (mem_closedBall_self hr.le) ?_) hr'
    rw [mem_closedBall, dist_comm, dist_self_add_right]
    exact hp.trans hrn.le
  have herr := (trustRegion_model_error hB (fun z hz => hd z (hseg hz)) (hL.mono hseg)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg p) hp 2) ha.le)
  have hsmall : a * δ ^ 2 ≤ (1 - η) * -quadraticObjective B (-gradient f x) p := by
    rw [sq, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hcn.le hδ.le).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hpred (sub_pos.mpr hη').le
  have hacc : TrustRegionAccepts (f x - f (x + p)) (-quadraticObjective B (-gradient f x) p) η := by
    refine ⟨hpos, (le_div_iff₀ hpos).mpr ?_⟩
    linarith only [(neg_le_abs _).trans (herr.trans hsmall)]
  exact ⟨hacc, sub_pos.mp (hacc.decrease hη)⟩

end Optimlib
